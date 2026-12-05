[← Back](README-ja.md) | [English](d-2-4-2-18-FirstClass.md) | [Japanese](d-2-4-2-18-FirstClass-ja.md)

# 部屋の最初のフレームはレコードのクラスにある

部屋のフレームの歩き（`LoopTime.recCheckB`）は、どのフレームも画面の 1 つ目のバッファのクラスから始める: 制御 0 で `L` のパターン、または制御 6 で `L₆`、`M₆`、`N₆` のパターン（[鎖の 3 つ目のフレームの終わり](d-2-4-2-17-ChainEnd-ja.md)）。どのクラスにもないフレームは歩き (i) が知ることから歩き、そこでルートは画面の更新のループの時間（`roomLateU`）とそのポインタ越しの読み（`roomReads`）を求める。ラウンド 46 までは、部屋の最初のフレームがこのフレームの 1 つだった（`U₄(n)` に `n = b` の場合がある）: 部屋の最初の制御の時点で、歩きは 1 つ目のバッファを知らなかった。

**主張.** 1 つ目の切り替えの時間の段で制御をもつ状態はどれも、画面のバッファの制御 0 と、`L` の 1 つのパターンのバイトを知っている。だからこの段の中の制御をもつ機械（部屋の最初の制御 `b`）は `L` のクラスで始まり、歩き (ii) は部屋の最初のフレームを、制御 0 からのほかのフレームと同じようにとる。すると `roomLateU` と `roomReads` が要るのはフレーム `U₅` だけになる: 鎖の 4 つ目から先のフレームと、4 フレーム以上の鎖の次のフレーム。`U₅` は `U₄` から部屋の最初のフレームを除いたもの。

これは証明した。ROM の上の検査もある（`recL0` での `firstCheck`。私的な `Proof/FirstClass.lean` で `native_decide`）。場 `roomLateU` と `roomReads` を狭めた: どちらも `U₄(n)` の代わりに `U₅(n)` を求める。なくなった場はない。足した場はない。

`c(m)` は画面のバッファの制御。`Pat(s, m)`: 機械 `m` がパターン `s` のバイトを持つ。`InPat(v, L, m) := c(m) = v ∧ ∃ s ∈ L, Pat(s, m)`。`tr_n(j)` はフレーム `n` の `j` 命令のあとの機械。

## 主張の式

```
rowPat(L, S)  :=  S が制御を決めるバイトを知る  ∧  (S が制御をもつ  →  S が c = 0 を知る  ∧  ∃ s ∈ L, S が s のバイトを知る)
firstCheck(L) :=  ∀ row ∈ timeRows,  ∀ S ∈ row,  rowPat(L, S)

first_pat        :  firstCheck(L)  ∧  ctlI < 2048  ∧  (∀ s ∈ L, ∀ p ∈ s, p.1 < 4096)  ∧  InRowsT(m)  ∧  controllable(m)  →  InPat(0, L, m)
firstCheck_mono  :  (∀ s ∈ L, s ∈ L')  ∧  firstCheck(L)  →  firstCheck(L')

U₅(n)  :=  b + 2 < n  ∧  c(seq(n − 1)) = 6  ∧  c(seq(n − 2)) = 6  ∧  c(seq(n − 3)) = 6  ∧
           (c(seq n) = 6  ∨  (b + 3 < n  ∧  c(seq(n − 4)) = 6))
U₄(n)  ↔  n = b  ∨  U₅(n)                                       （u4_of_u5、u5_of_u4）

loop_sites_first :  LoopTime.loop_sites_of_rows の前提、recCheckB の L での firstCheck(L)、そして
                    lateU :  ∀ n, b ≤ n < a ∧ U₅(n) → ∀ j, LateS(scrL, 7,500, tr_n(j))
                    reads :  ∀ n, b ≤ n < a ∧ U₅(n) → ∀ j, ReadsAt(ptrS, tr_n(j))
                    →  ∀ n, b ≤ n < a → ∀ j, SiteOK(tr_n(j))
```

`loop_sites_of_rows`（ラウンド 46）は `lateU` と `reads` を `U₄` で求める。`loop_sites_first` はそれを `U₅` でだけ求める。`U₅(n)` はフレーム `n − 4` から `n` の始まりの条件で、どちらの結論の否定でもない。`U₅(n) → U₄(n)` なので、どちらの前提も前より求めることが少ない。

Lean: `Theorems/FirstClass.lean`（新: `rowPat`、`rowsPat`、`firstCheck`、`pat_of_invL`、`first_pat`、`rowPat_mono`、`firstCheck_mono`、`U5`、`u4_of_u5`、`u5_of_u4`、`loop_sites_first`）。`Theorems/BufferEnd.lean`（`FactsE.music`）。`Theorems/Route.lean`（`roomLateU`、`roomReads`、`ChangesK.roomSites`）。私的: `Proof/FirstClass.lean`（新、`first_class_check`）、`Proof/SiteMusic.lean`（`buffer_music`）。定理が使う公理は `propext`、`Classical.choice`、`Quot.sound` だけ。`ChangesK.roomSites`（`Route`）はいま `loop_sites_first` を使う。`BufferEnd.FactsE.music` は `recCheckB` と同じ `L₀` での `firstCheck` を持つ。`chg` の場（どの `j` でも）:

```
roomLateU  :  b₁ ≤ n < a₂  ∧  U₅(n)  →  LateS(scrL, 7,500, tr_n(j))          前は  … ∧ U₄(n) → …
roomReads  :  b₁ ≤ n < a₂  ∧  U₅(n)  →  ReadsAt(ptrS, tr_n(j))               前は  … ∧ U₄(n) → …
```

`loop_sites_first` は `loop_sites_of_rows` を 2 か所変えたもの: 部屋の最初のフレームのクラスは `first_pat` からの `InPat(0, L, seq b)`（前は `U₄(b)`）。鎖のあとのフレームは `U₅` に入れる（`b` よりあとなので `u5_of_u4` で `U₄` から）。

## しくみ

**段.** `PipeChangeEnd` は 1 つ目の切り替えのフレームについて、部屋の最初の制御までの抽象状態の段を証明する。`BufferControl.startCheckC` は、この段の制御をもつ状態が制御 0 を知ることを検査する。`firstCheck` はさらに、そのような状態が `L` の 1 つのパターンのバイトをすべて知ることを検査する。部屋の最初の制御の時点で、1 つ目のバッファにはゲームタイマーのレコードがある（切り替えのフレームが書いた）。だからそこではタイマーのレコードのパターン（オフセット 6）を知っている。

**クラス.** 段の中の機械は、どれかの状態の下にある（`InvL`）。機械が制御をもつなら、状態も制御をもつ。状態は制御を決めるバイトを知っているから（`SurfaceFrames.controllable_of_known`）。状態は制御 0 とパターンを知っているので、機械もそれを持つ（`BufferRecords.inPat_of`）。

## 測ったこと

`buffer-ctl-check FM2 0 d24f`（ネイティブ。パターン `L` は `buffer-ctl-check … d24p` が作るもので、`P₀` は入れない。`firstCheck_mono` により `L` での検査から `L ++ P₀` での検査が出る）:

* 1 つ目の切り替えの時間の段: 1 段、14,224 状態、どれも制御をもつ。
* `d24p` が作る `L`: 19 パターン（探索 153 秒）。
* `L` のクラスにある制御をもつ状態: 14,224 のうち 14,224。
* この 19 パターンでの `FirstClass.firstCheck`: true、32 秒（exit 0）。
* 私的な `Proof/FirstClass.lean` は `recL0`（`L` と `P₀`、36 パターン）での `firstCheck` を `native_decide` で証明する: 私的なビルドで 34 秒（exit 0）。

実際のフレーム: 部屋の最初のフレームを除いたフレーム `U₄` は、フレーム `U₅` のこと。ラウンド 46 の `recreal100` は、小さいプレイヤーで 0、大きいプレイヤーで 0 と数えた（それぞれ 100 走行）。このラウンドの `buffer-ctl-check FM2 10 recreal` は、5,263 フレーム（小さい 10 走行）で 0、6,000 フレーム（大きい 10 走行）で 0 と数えた（exit 0）。

## 証明していないこと

* フレーム `U₅`（鎖の 4 つ目から先のフレーム、4 フレーム以上の鎖の次のフレーム）での `roomLateU`、`roomReads`。`U₅(n)` には、操作が 6 で始まるフレームが 4 つ続くことが要る。ラウンド 48 では 1 つも見つからなかった（このリポジトリの外の測るプログラム、部屋でのムービーのフレームから。大きい走りは始めにプレイヤーの大きさを書きかえて大きくした）:
  * ランダムな走り、小 3,000 と大 3,000（2,429,424 フレーム、操作が 6 で始まるフレーム 34,951）: 走りのなかでいちばん長い続きは 3（小 115 走り、大 485 走り）。
  * これらの走りで続きを始める 25,712 の異なる状態（プレイヤーのバイトとブロックのバッファ）から、11 の入力の 3 フレームのすべての列（1,777,523 フレーム）: その状態からのいちばん長い続きは、1 が 21,718、2 が 2,891、3 が 1,103、4 は 0。

  そういうフレームが 4 つ続かなければ、`U₅` は成り立たず、2 つのフィールドは要らなくなる。証明に要るもの: フレームの始めで操作が 6 なのは、コインを消したフレームのあとだけ。1 つのフレームが消すコインは多くても 1 つ（衝突のルーチンはコインで終わる）。4 つ続くフレームの読みの点が 4 つのコインに会えないこと。最後のものには、部屋のフレームでの速さの上限、読みの点のずれ、コインのマスと、16 で割った余りの位置、速さ、プレイヤーの近くに残るコインの上の有限の抽象が要る。
* `roomOff₆`（変えていない。そのフレーム、操作が 6 で 2 つ続くフレームは実際にある）。
* `roomRead`: 実際の走りで偽（ラウンド 48、[頭の読みを地図の頭のマスから](d-2-4-2-10-HeadFree-ja.md)）。
