mutual
structure ControlSequence where
  name : String
  expandable : Bool -- 展開可能かどうか
  expanding : Bool -- 展開するかどうか
  arity : Nat -- ほんとうならパラメータ仕様をパースするべき
  expands : List Token -- 何に展開されるか
  deriving Repr

inductive Token where
  | character (c : Char)
  | cs (cs : ControlSequence)
  deriving Repr
end

structure State where
  input : List Token
  expanded : List Token
  deriving Repr

/- トークンリストの展開 -/
inductive Step : State -> State -> Prop where

  | char
    (hInput : before.input = Token.character c :: rest) :
    Step before
      {before with
        input := rest,
        expanded := before.expanded ++ [Token.character c]}

  | expandingMacro
    (hMacro : cs.name ≠ "expandafter" ∧ cs.name ≠ "noexpand")
    (hExpandable : cs.expandable = true)
    (hExpanding : cs.expanding = true)
    (hArity : cs.arity ≤ rest.length)
    (hInput : before.input = Token.cs cs :: rest) :
    Step before
      {before with
        input := rest.drop cs.arity,
        expanded := before.expanded ++ cs.expands}

  | noExpandingMacro
    (hMacro : cs.name = "expandafter" ∧ cs.name = "noexpand")
    (hExpandable : cs.expandable = true)
    (hExpanding : cs.expanding = false)
    (hInput : before.input = Token.cs cs :: rest) :
    Step before
      {before with
        input := rest,
        expanded := before.expanded ++ [Token.cs cs]}

  | expandafter
    (hEA : cs.name = "expandafter")
    (hInput : before.input = Token.cs cs :: Token.cs t :: rest)
    (hExpandRest : Step {before with input := rest} after):
    Step before
      {before with
        input := Token.cs {t with expanding := true} :: after.expanded}

  | expandafterChar
    (hEA : cs.name = "expandafter")
    (hInput : before.input = Token.cs cs :: Token.character c :: rest) :
    Step before
      {before with
        input := Token.character c :: rest}

  | noexpandCS
    (hNE : cs.name = "noexpand")
    (hInput : before.input = Token.cs cs :: Token.cs cs :: rest) :
    Step before
      {before with
        input := Token.cs {cs with expanding := false} :: rest,
        expanded := before.expanded}

  | noexpandChar
    (hNE : cs.name = "noexpand")
    (hInput : before.input = Token.cs cs :: Token.character c :: rest) :
    Step before
      {before with
        input := Token.character c :: rest,
        expanded := before.expanded}

  | other
    (cs : ControlSequence)
    (rest : List Token)
    (hInput : before.input = Token.cs cs :: rest) :
    Step before
      {before with
        input := rest}

inductive StepStar : State → State → Prop where
  | refl (s : State) :
      StepStar s s
  | trans {s₁ s₂ s₃ : State}
      (h  : Step s₁ s₂)
      (hs : StepStar s₂ s₃) :
      StepStar s₁ s₃




def chrA : Token := Token.character 'a'
def chrB : Token := Token.character 'b'
def chrX : Token := Token.character 'x'

def csA : ControlSequence :=
  { name := "a", expandable := true, expanding := true, arity := 0, expands := [chrA] }
def csX : ControlSequence :=
  { name := "x", expandable := true, expanding := true, arity := 1, expands := [chrX] }

def tokA : Token := Token.cs csA
def tokX : Token := Token.cs csX

example : Step {input := [chrA], expanded := []} {input := [], expanded := [chrA]} := by
  exact Step.char rfl

example : StepStar {input := [chrA, chrB], expanded := []} {input := [], expanded := [chrA, chrB]} := by
  apply StepStar.trans (Step.char rfl)
  apply StepStar.trans (Step.char rfl)
  exact StepStar.refl {input := [], expanded := [chrA, chrB]}

theorem cs_not_special (cs : ControlSequence)
    (hName : cs.name ≠ "expandafter")
    (hName2 : cs.name ≠ "noexpand") :
  cs.name ≠ "expandafter" ∧ cs.name ≠ "noexpand" := by
  constructor
  · exact hName
  · exact hName2

theorem expandsCS_A : Step {input := [tokA], expanded := []} {input := [], expanded := [chrA]} := by
  have hMacro : csA.name ≠ "expandafter" ∧ csA.name ≠ "noexpand" :=
    cs_not_special csA (by simp [csA]) (by simp [csA])
  have hInput : ({input := [tokA], expanded := []} : State).input
    = Token.cs csA :: [] := by rfl
  have hArity : csA.arity ≤ 0 := by simp [csA]
  exact Step.expandingMacro hMacro rfl rfl hArity hInput -- 4つめの仮定はrflでは解けない

theorem expandsCS_A_2 :
  Step {input := [tokA], expanded := []}
       {input := [], expanded := [chrA]} := by
  refine Step.expandingMacro (cs := csA) ?_ ?_ ?_ ?_ ?_
  · exact cs_not_special csA (by simp [csA]) (by simp [csA])
  · rfl
  · rfl
  · simp [csA]
  · rfl

theorem expandsCS
  (h : t = Token.cs cs ∧ cs.name ≠ "expandafter" ∧ cs.name ≠ "noexpand")
  (hExpandable : cs.expandable = true)
  (hExpanding  : cs.expanding  = true)
  (hArity : cs.arity ≤ ts.length) :
  Step {input := t :: ts, expanded := already_expanded}
       {input := ts.drop cs.arity, expanded := already_expanded ++ cs.expands} := by
  obtain ⟨ht, hNotEA, hNotNoexpand⟩ := h
  rw [ht]
  exact Step.expandingMacro
    (by simp [hNotEA, hNotNoexpand])
    hExpandable
    hExpanding
    hArity
    (by simp)


/-- expandafterはプリミティブなので、EAとして定義しちゃう -/
def EA : ControlSequence :=
  { name := "expandafter", expandable := true, expanding := false, arity := 0, expands := [] }

def tokEA : Token := Token.cs EA

def sTriple : State :=
  { input := [tokEA, tokEA, tokEA, tokA, chrB], expanded := [] }

def sSingle : State :=
  { input := [tokEA, tokA, chrB], expanded := [] }

theorem expandsOneEA_refine
  : Step {input := [tokEA, tokX, tokA], expanded := []}
         {input := [Token.cs {csX with expanding := true}, chrA], expanded := []} := by
  refine Step.expandafter
    (cs := EA) (rest := [tokA])
    (before := {input := [tokEA, tokX, tokA], expanded := []})
    (after := {input := [], expanded := [chrA]})
    ?_ ?_ ?_
  · rfl
  · rfl
  · exact expandsCS_A

theorem expandsOneEA
  : Step {input := [tokEA, tokX, tokA], expanded := []}
         {input := [Token.cs {csX with expanding := true}, chrA], expanded := []} := by
  have hInput :
    ({input := [tokEA, tokX, tokA], expanded := []} : State).input
      = Token.cs EA :: Token.cs csX :: Token.cs csA :: [] := rfl
  have hExpandRest : Step {input := [tokA], expanded := []}
                          {input := [], expanded := [chrA]} := expandsCS_A
  exact Step.expandafter rfl hInput hExpandRest --  exact Step.expandafter rfl hInput hExpandRest -- プリミティブにしてるのでhEAのような仮定をわざわざ主張したり構成したりしなくてよく、 rfl で済む

/-- これ以上 Step できない状態 -/
def fullyExpanded (s : State) : Prop :=
  s.input = []

def expandsAll (before : State) (after : State) : Prop :=
  StepStar before after ∧ fullyExpanded after

def expandedEq (s₁ : State) (s₂ : State) : Prop :=
  ∃ s s',
   expandsAll s₁ s  ∧ expandsAll s₂ s' ∧ s.expanded = s'.expanded

theorem expandsTwoEA
  : expandsAll
    {input := [tokEA, tokEA, tokX, tokA], expanded := []}
    {input := [], expanded := [chrX]} := by
  constructor
  ·
    -- Step on [tokX, tokA] to produce after.expanded = [chrX]
    have hMacroX : csX.name ≠ "expandafter" ∧ csX.name ≠ "noexpand" :=
      cs_not_special csX (by simp [csX]) (by simp [csX])
    have hArityX : csX.arity ≤ ([tokA] : List Token).length := by
      simp [csX]
    have hInputX :
      ({input := [tokX, tokA], expanded := ([] : List Token)} : State).input
        = Token.cs csX :: [tokA] := by
      rfl
    have hExpandRest :
      Step {input := [tokX, tokA], expanded := ([] : List Token)}
           {input := [], expanded := [chrX]} := by
      exact Step.expandingMacro hMacroX (by simp [csX]) (by simp [csX]) hArityX hInputX

    -- expandafter on the first two EA tokens
    have hInputEA :
      ({input := [tokEA, tokEA, tokX, tokA], expanded := ([] : List Token)} : State).input
        = Token.cs EA :: Token.cs EA :: [tokX, tokA] := by
      rfl

    apply StepStar.trans (Step.expandafter (before := {input := [tokEA, tokEA, tokX, tokA], expanded := []})
                                         (cs := EA) (t := EA) (rest := [tokX, tokA])
                                         rfl hInputEA hExpandRest)
    -- now input = [Token.cs {EA with expanding := true}, chrX], expanded = []
    apply StepStar.trans
      (Step.other (before := {input := Token.cs {EA with expanding := true} :: [chrX], expanded := []})
                  {EA with expanding := true} [chrX] rfl)
    -- now input = [chrX]
    apply StepStar.trans
      (Step.char (before := {input := [chrX], expanded := []}) (c := 'x') (rest := []) rfl)
    exact StepStar.refl _
  · rfl

theorem step_tokX_tokA (already : List Token) :
  Step {input := [tokX, tokA], expanded := already}
       {input := [], expanded := already ++ [chrX]} := by
  have hMacroX : csX.name ≠ "expandafter" ∧ csX.name ≠ "noexpand" :=
    cs_not_special csX (by simp [csX]) (by simp [csX])
  have hExpandableX : csX.expandable = true := by simp [csX]
  have hExpandingX  : csX.expanding  = true := by simp [csX]
  have hArityX : csX.arity ≤ ([tokA] : List Token).length := by simp [csX]
  have hInputX :
    ({input := [tokX, tokA], expanded := already} : State).input
      = Token.cs csX :: [tokA] := by rfl
  exact Step.expandingMacro hMacroX hExpandableX hExpandingX hArityX hInputX

theorem expandsTwoEA_refine
  : expandsAll
    {input := [tokEA, tokEA, tokX, tokA], expanded := []}
    {input := [], expanded := [chrX]} := by
  constructor
  ·
    refine StepStar.trans
      (s₁ := {input := [tokEA, tokEA, tokX, tokA], expanded := []})
      (s₂ := {input := Token.cs {EA with expanding := true} :: [chrX], expanded := []})
      (s₃ := {input := [], expanded := [chrX]})
      ?_ ?_
    · refine Step.expandafter -- StepStar.transのs₁, s₂, s₃を明示しているので、beforeを明示する必要はない。以降も同じ
        (cs := EA) (rest := [tokX, tokA])
        (after := {input := [], expanded := [chrX]})
        ?_ ?_ ?_
      · rfl
      · rfl
      · simpa using (step_tokX_tokA [])
    · refine StepStar.trans
        (s₁ := {input := Token.cs {EA with expanding := true} :: [chrX], expanded := []})
        (s₂ := {input := [chrX], expanded := []})
        (s₃ := {input := [], expanded := [chrX]})
        ?_ ?_
      · refine Step.expandafterChar
          rfl rfl
      · refine StepStar.trans
          (s₁ := {input := [chrX], expanded := []})
          (s₂ := {input := [], expanded := [chrX]})
          (s₃ := {input := [], expanded := [chrX]})
          ?_ ?_
        · refine Step.char
            rfl
        · exact StepStar.refl _ -- s₃と同じもの
  · rfl

theorem expandsTwoEA_fixed_X :
  expandsAll
    {input := [tokEA, tokEA, tokX, tokA], expanded := []}
    {input := [], expanded := [chrX]} := by
  constructor
  ·
    have hExpandRest :
      Step {input := [tokX, tokA], expanded := ([] : List Token)}
           {input := [], expanded := [chrX]} := by
      simpa using (step_tokX_tokA ([] : List Token))

    have hInputEA :
      ({input := [tokEA, tokEA, tokX, tokA], expanded := ([] : List Token)} : State).input
        = Token.cs EA :: Token.cs EA :: [tokX, tokA] := by
      rfl

    apply StepStar.trans
      (Step.expandafter (before := {input := [tokEA, tokEA, tokX, tokA], expanded := []})
                        (cs := EA) (t := EA) (rest := [tokX, tokA])
                        rfl hInputEA hExpandRest)

    apply StepStar.trans
      (Step.other (before := {input := Token.cs {EA with expanding := true} :: [chrX], expanded := []})
                  {EA with expanding := true} [chrX] rfl)

    apply StepStar.trans
      (Step.char (before := {input := [chrX], expanded := []}) (c := 'x') (rest := []) rfl)

    exact StepStar.refl _
  · rfl




/-- 文字のみのトークン列 -/

theorem expandsOneChar
  (t : Token) (h : ∃ c, t = Token.character c) :
  Step {input := t :: ts, expanded := already_expanded}
       {input := ts, expanded := already_expanded ++ [t]} := by
  obtain ⟨c, hc⟩ := h
  rw [hc] -- hcの世界（tがToken.character cで置き換えられている）
  -- cases hc --Eqが帰納型なのでこう書いてもいいらしい
  exact Step.char rfl

-- obtain ⟨c, hc⟩ := h
-- simp [hc]

-- obtain ⟨c, rfl⟩ := h

-- rcases h with ⟨c, rfl⟩

theorem expandsAll_chars {already_expanded : List Token}
  (ts : List Token)
  (h : ∀ t ∈ ts, ∃ c, t = Token.character c) :
  expandsAll { input := ts, expanded := already_expanded }
             { input := [], expanded := already_expanded ++ ts} :=
by
  induction ts generalizing already_expanded with
  | nil =>
    constructor
    · simp -- already_expanded ++ [] を already_expandedに簡約している
      exact StepStar.refl {input := [], expanded := already_expanded}
    · rfl
  | cons t ts ih =>
    constructor
    ·
      -- 「帰納法の仮定ihをt::tsのtsで具体化したもの（そのときのexpandedはalready_expanded ++ [t]）」がほしい
      -- しかし、ihに渡すための仮定に使えるhは、t::ts 向け
      -- そのため、ts向けのhを作る
      have h_for_ts : ∀ u ∈ ts, ∃ c, u = Token.character c := by
        intro u hu --  ∀ u , u ∈ ts,
        exact h u (by simp [hu])
        -- ↑ hのuによる具体化は「(u ∈ t :: ts)」を期待するが、huは「(u ∈ ts)」
        -- 「ts の要素であれば、t :: ts の要素でもある」は自明ではないけど、simpで自動生成できる

      obtain ⟨ih_ts, _⟩ := @ih (already_expanded ++ [t]) h_for_ts -- 帰納法の仮定ihをt::tsのtsで具体化したもの
      apply StepStar.trans (expandsOneChar t (h t (by simp))) -- tがcharacterであることを使って展開
      simpa [List.append_assoc] using ih_ts -- ih_tsでゴールの意図は証明できるんだけど、型が合わないのでsimpで合わせる

    · rfl

/- \A → \B → c を証明するための妥協 -/

def chrC : Token := Token.character 'c'

def csB : ControlSequence :=
  { name := "B", expandable := true, expanding := true, arity := 0, expands := [chrC] }

def csA_to_B : ControlSequence :=
  { name := "A", expandable := true, expanding := true, arity := 0,
    expands := [Token.cs csB] }

def tokB : Token := Token.cs csB
def tokA_to_B : Token := Token.cs csA_to_B

/-- 一段階展開の出力を再び input にして繰り返す -/
inductive ExpandsFully : List Token → List Token → Prop where
  | chars {ts : List Token}
      (h : ∀ t ∈ ts, ∃ c, t = Token.character c) :
      ExpandsFully ts ts
  | step {ts out result : List Token}
      (h  : Step {input := ts, expanded := []} {input := [], expanded := out})
      (hs : ExpandsFully out result) :
      ExpandsFully ts result

theorem step_A_to_B :
  Step {input := [tokA_to_B], expanded := []}
       {input := [], expanded := [tokB]} := by
  refine Step.expandingMacro (cs := csA_to_B) ?_ ?_ ?_ ?_ ?_
  · exact cs_not_special csA_to_B (by simp [csA_to_B]) (by simp [csA_to_B])
  · rfl
  · rfl
  · simp [csA_to_B]
  · rfl

theorem step_B_to_c :
  Step {input := [tokB], expanded := []}
       {input := [], expanded := [chrC]} := by
  refine Step.expandingMacro (cs := csB) ?_ ?_ ?_ ?_ ?_
  · exact cs_not_special csB (by simp [csB]) (by simp [csB])
  · rfl
  · rfl
  · simp [csB]
  · rfl

/-- \Aを展開しきるとcになる -/
theorem expands_A_fully_to_c : ExpandsFully [tokA_to_B] [chrC] := by
  refine ExpandsFully.step step_A_to_B ?_
  refine ExpandsFully.step step_B_to_c ?_
  exact ExpandsFully.chars (by simp [chrC])
