set_option diagnostics true
/-
# TeXから始めるLean言語

「Leanが気になるけど、証明とかできて何がうれしいの？」って感じている人も少なくないと思います。
すっきり答えられる見識があるわけではないのですが、証明といっても特に身構える必要はないと思うよ、という話をします。
題材は「TeXの展開処理」です。

## TeXの展開処理をモデル化する

定理証明環境における「証明」は、数学のテストにおける「証明問題」の解答をプログラミング言語で書くようなものではありません。
どちらかというと、「**気になる対象を形式化し、その性質についての証明を与えることで、形式化した概念の正しさを保証する**」という使い方が想定されていると思います。
気になる対象が自然数なら、ペアノの公理という形式化された自然数のモデルをLeanで表現することで、いろんな性質をLeanで証明できるようになります。
本記事では、ぼくにとっては自然数よりも気になる対象である「TeXの展開処理」を題材に、その性質をLeanで証明してみようというわけです。

なにはともあれ、TeXの展開処理をLeanで扱うには、自然数に対するペアノの公理のような「いい感じのモデル」が必要です。
TeXの処理系にはいくつかの実装があり、それ自体もモデルではあるんですが、いかんせん既存のTeXの実装はLeanによる証明には使えません。

手始めに、TeXの展開処理の対象である「トークン」のモデルを考えましょう。
言い換えると、ここではTeXの字句解析についてはすっ飛ばして、字句解析が終わって得られるトークン列に対する展開処理だけを扱うことにします。
TeXのトークンは、ものすごく大雑把にわけると「文字またはコントロールシーケンス（先頭が「`\`」のやつとか）」がほとんどなので、とりあえずそれらの直和として定義します。
-/

mutual
  inductive Token where
    | character (c : Char)
    | cs (cs : ControlSequence)

  structure ControlSequence where
    arity : Nat
    expands : List Token
end

/--
Leanでは直和を定義するには帰納型`inductive`を使うのがセオリーっぽいです。
文字についてはLeanの組み込みの`Char`型でよいでしょう。
コントロールシーケンスについては、とりあえず展開によって消費する後続のトークンの数`arity`と、展開により得られる結果`expands`を持つ構造体として定義しておきました。
`expands`を「`Token`のリスト」として定義したいので、これらは`mutual`で括る必要があります。

続いて、このような`Token`のリストに対する「展開」を考えましょう。
直感的には「展開前のトークンリスト」と「展開後のトークンリスト」で表現できそうです。

```lean
inductive Step : List Token -> List Token -> Prop where
  | char
    (hInput : before = Token.character c :: rest) :
    Step' before rest
  | cs
    (cs : ControlSequence)
    (hInput : before = Token.cs cs :: rest) :
    Step' before (rest.drop cs.arity)
```

しかしこれだと、「展開前のトークンリスト」の中身に関係なく、最終的に「展開後のトークンリスト」が空リストに行きつくだけです。
要するに、「展開中のトークンリスト」と「展開で得られるトークンリスト」についての性質が何も表現できていません。

というわけで、「展開中のトークンリスト」と「展開で得られるトークンリスト」を表現するために、「トークンリストの状態」を表す型を定義することにします。その状態間の遷移として展開を表現すればよいでしょう。
-/

structure State where
  input : List Token    -- 展開中のトークンリスト
  expanded : List Token -- 展開で得られるトークンリスト

inductive Step : State -> State -> Prop where
  | char
    (hInput : before.input = Token.character c :: rest) :
    Step before
         {before with
           input := rest,
           expanded := before.expanded ++ [Token.character c]}

  | cs
    (hInput : before.input = Token.cs (cs : ControlSequence) :: rest) :
    Step before
         {before with
           input := rest.drop cs.arity,
           expanded := before.expanded ++ cs.expands}
/--

## 具体例を証明してみる

ここまでの定義が妥当かどうか、さっそく何か証明して確かめてみたいところです。
まずは具体的な例から考えてみることにします。
文字`a`と`b`からなるトークンリストを1回展開したら、展開済みのトークンリストは`a`で、残りのトークンリストは`b`になるはずなので、これを証明してみましょう。
-/

def chrA : Token := Token.character 'a'
def chrB : Token := Token.character 'b'

example : Step {input := [chrA, chrB], expanded := []}
               {input := [chrB], expanded := [chrA]} := by
  exact Step.char rfl

/--
当たり前すぎる事実なので、`Step.char`の定義そのままであり、`rfl`で証明できます。
このモデルに対するはじめての証明ができました！

文字だけでなくコントロールシーケンスの例も試してみましょう。
こちらも文字の場合と同じように証明できますが、Leanが`before`を推論できなかったので、これを明示しています。
-/

def csA : Token := Token.cs ({ arity := 1, expands := [chrA] } : ControlSequence)

example : Step {input := [csA, chrB], expanded := []}
               {input := [], expanded := [chrA]} := by
  exact Step.cs
          (before := {input := [csA, chrB], expanded := []})
          rfl

/--
さて、`Step`で表現されているのは「1回」の展開ですが、その推移的閉包を取ることで「展開の繰り返し」も表現できます。
-/

inductive StepStar : State → State → Prop where
  | refl (s : State) :
      StepStar s s
  | trans {s₁ s₂ s₃ : State}
      (h  : Step s₁ s₂)
      (hs : StepStar s₂ s₃) :
      StepStar s₁ s₃
/--

`StepStar`を使えば、「トークンリスト`ab`に対する展開を繰り返すといつか展開結果が`ab`になる」が次のように示せます。
-/

example : StepStar {input := [chrA, chrB], expanded := []}
                   {input := [], expanded := [chrA, chrB]} := by
  apply StepStar.trans (Step.char rfl)
  apply StepStar.trans (Step.char rfl)
  exact StepStar.refl {input := [], expanded := [chrA, chrB]}

/--

## より一般的な性質を証明する

ここまでは、`ab`という2つの文字からなる具体的なトークンリストに対する展開を見てきました。
これだけならユニットテストにおけるアサーションと同じで、`ab`でないトークンリストに対する性質は何も言えません。

より一般的な性質も証明してみましょう。
たとえば「トークンリストの先頭が文字のときに1回だけ展開を進めると、展開後の状態では「展開済みトークンリスト」にその文字が追加されている」という性質を証明してみます。
いろいろな書き方があると思いますが、ここでは「先頭のトークンは何かしらの文字である」ことを存在量化で表現してみます。

```lean
theorem expandsOneChar
  (h : ∃ c, t = Token.character c) :
  Step {input := t :: ts, expanded := already_expanded}
       {input := ts, expanded := already_expanded ++ [t]} := by
  sorry
```

これをどう証明すればいいでしょうか？
『ゼロから始めるLean言語入門』の第3章によると、存在量化の仮定は`obtain`タクティクを使って変数にばらしてやればよいらしいので、それに従います。
この場合は「`t : Token`は`Token.character c`という形をしている」という仮定を`hc`として取り出せば、それによりゴールを書き換えることで、`Step.char`を適用できるようになります。
-/

theorem expandsOneChar
  (t : Token) (h : ∃ c, t = Token.character c) :
  Step {input := t :: ts, expanded := already_expanded}
       {input := ts, expanded := already_expanded ++ [t]} := by
  obtain ⟨c, hc⟩ := h -- hcは「t = Token.character c」という仮定
  rw [hc] -- これで「hcが成り立ってる世界」になる（つまりtがToken.character cで置き換えらる）
  exact Step.char rfl

/-
最後の2行をまとめて`simp [hc]`で済ませることもできます。
タクティクを覚えるのはあまり重要ではなくて、証明すべき命題をどう記述するかのほうが悩みどころですね。

## 帰納法を使う

もっと一般的な性質として「文字のみからなるトークンリストを最後まで展開したら、同じトークンリストを展開済みトークンリストとして持つ状態に行きつく」という性質も証明してみましょう。

まずは「これ以上`Step`できない状態」を表す`fullyExpanded`と、「すべてのトークンリストを展開した状態」を表す`expandsAll`を定義します。
-/

def fullyExpanded (s : State) : Prop :=
  s.input = []

def expandsAll (before : State) (after : State) : Prop :=
  StepStar before after ∧ fullyExpanded after

/--
最初のトークンリストが「文字のみからなる」ことを表すには、いかにも全称量化が使えそうです。
「トークンが何らかの文字である」は先ほどの例で見たように存在量化で表現できるので、証明すべき命題はこう書けます。

```lean
theorem expandsAll_chars {already_expanded : List Token}
  (ts : List Token)
  (h : ∀ t ∈ ts, ∃ c, t = Token.character c) :
  expandsAll { input := ts, expanded := already_expanded }
             { input := [], expanded := already_expanded ++ ts} :=
```

展開の回数がわからないので、証明には帰納法を使うことになります。
全称量化の証明には、やはり『ゼロから始めるLean言語入門』の第3章に従って`constructor`を使えばよいのですが、そこから先の証明を通すにはいろいろと工夫が必要でした。

- 帰納法の仮定は`t :: ts`向けなので、`ts`向けにあつらえる必要がある。
- すでに展開済みのトークンリストである`already_expanded`をそのまま変数として使いたいが、それには`generalizing`というキーワードで`already_expanded`を汎化する必要がある。
- リストの結合として、生成される仮定では`cons`（`::`）が使われているが、実際に証明すべき命題では`++`（`List.append`）が使われていて、これらが自動では等しいとみなされない。そのため`simpa [List.append_assoc]`みたいなことを書く必要がある。

このあたりはChatGPT 5.2にだいぶお世話になっています。最終的には以下のように証明が書けました。
-/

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
      -- 「帰納法の仮定ihをt::tsのtsで具体化したもの（そのときのexpandedはalready_expanded ++ [t]）」が欲しい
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

/-

## この先は？

本記事ではTeXの展開処理をLeanでモデル化して証明するという試みを紹介しました。
「文字のみからなるトークンリストを展開すると文字のみからなるトークンリストになる」という単純な結果までしか紹介できませんでしたが、これを足がかりにモデル（具体的には`Token`と`Step`）を拡張していくことで、`\expandafter`や`\noexpand`などに関する性質も証明できるようになるはずです。
自分が（主にLeanの勉強を目的として）`\expandafter`の具体例をいくつか証明するところまでやってみている様子が[ここ](https://live.lean-lang.org/#codez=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)で見られるはずです。
リポジトリはこちら。

- <>

いつかもっと本格的にTeX言語の意味論みたいな話をLeanでやってくれる人が現れると面白いですね。

-/
