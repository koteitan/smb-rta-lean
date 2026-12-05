[← Back](README-ja.md) | [English](e-2-10-3-36-StopParts.md) | [Japanese](e-2-10-3-36-StopParts-ja.md)

# `hstep` に従うフレームのあとでは、マリオが画面のずっと右にいるときに補正は走らない

第 45 ラウンド（[足場の処理が走らなければ、マリオを動かした押し戻しはそのフレームの最後の押し戻し](e-2-10-3-35-PlatformOff-ja.md)）は、フィールド `Moves.stop` を、`hstep` に従うフレームだけのあとのフレームで、スクロールの処理の呼び出し `Q` のあとで補正が走り、そこでマリオが画面の左端から `256 − amt₁` px 以上右にいるところ（`PlatformOff.UndoF`）でだけ求めていました。ここでは、その場合が起きないことを示します。フィールド `Moves.stop` はなくなり、構造 `Moves` とフィールド `OnFrames.moves` もなくなります。証明は、`hstep` に従うフレームの上でのポテンシャルの限りです。そのために、フィールド `endKeep` の代わりに 1 状態の条件を 2 つ置きます。

**主張（第 46 ラウンド）.** 次のように書きます。

```
a = seq (j − 1)   数えるフレーム j の始め;  b = seq j  その終わり;  Q = trace k  到着のあとのスクロールの処理の呼び出し（PlayerSubs）
s(m)              横の当たりのタイマー;  t = 押し戻しの値（PushTimer.pushT）
p(m)  := pixel16(m) − left16(m)                  画面の上のマリオの位置（placeOf）
Φ(m)  := p(m) + 8·s(m)                            ポテンシャル（phiOf）
pfs(m)            位置のバイト（スクロールの処理が 2 つのしきい値 thr1 < thr2 と比べるバイト）;  lock(m) スクロールのロック
X(m)              移動がスクロールのために書くバイト;  amt₁ 右の補正の量
decT(s) := s = 0 なら 0、そうでなければ s − 1
PlaceB(m)  :=  s(m) ≤ 1  ∧  lock(m) = 0   →   pfs(m) = p(m) mod 256
Allows(Q)  :=  lock(Q) = 0 ∧ thr1 ≤ pfs(Q) ∧ s(Q) = 0 ∧ 1 ≤ X(Q) ≤ 128
Y(Q)       :=  thr2 ≤ pfs(Q) または X(Q) < two なら X(Q)、そうでなければ X(Q) − 1      （two: スクロールの処理が X と比べる定数）
phiTop     :=  max(thr2, thr1 + 8, 8·t)
```

1. `StopParts.side_fall`（タイマーはちょうど 1 減る）: 操作中の `m` から始まり（`StartK`）、タイマーの制御が 0 で s(m) ≤ t、命令が `CleanK` を満たすフレームでは、プレイヤーの処理への最初の到着でのタイマーは decT(s(m)) で、スクロールの処理の呼び出しでも同じです。
2. `StopParts.scroll_exact`、`StopParts.scroll_callX`（スクロールのちょうどの量）: `Q` から呼び出しの次の命令まで

```
¬Allows(Q)  →  left16' = left16(Q)
 Allows(Q)  →  left16' = (left16(Q) + Y(Q)) mod 2¹⁶
```

3. `MoveScroll.move_xsG`（どのバイトでも `Q` でのピクセル）: R をプレイヤーの処理への最初の到着として

```
1 ≤ X(Q) ≤ 128   →   pixel16(Q) = pixel16(R) + X(Q)  ∧  X(Q) ≤ 8
それ以外          →   pixel16(Q) ≤ pixel16(R)
```

4. `Moves.moveQ`（第 42 ラウンド）と `Moves.moveQM`（新しいもの。押した側がマスクされたフレーム）: P(Q) = P(a) + 16·v(Q)。
5. `SurfaceFrames.OnFrames.placeQ`: 数えるフレームのスクロールの処理の呼び出し `Q` のどれでも p(Q) ≤ p(a) + 8。
6. `SurfaceFrames.OnFrames.phiStep`: `hstep` に従う（`Follow`）数えるフレームで、きれいな `a` から、lock(a) = 0、PlaceB(a)、s(a) ≤ t、タイマーの制御 0、足場の力 0、左端のページが 255 でないとき

```
Φ(a) ≤ M  ∧  thr2 ≤ M  ∧  thr1 + 8 ≤ M  ∧  8·t ≤ M  ∧  M + 8 + amt₁ < 256   →   Φ(b) ≤ M
```

7. `SurfaceFrames.OnFrames.phiAll`: 数えるフレームの始めのどれでもロックが 0 で `PlaceB` が成り立ち、Φ(seq 0) ≤ M のとき、フレーム `1 … h − 1` が `hstep` に従えば、どの i < h でも Φ(seq i) ≤ M。
8. `SurfaceFrames.OnFrames.placeBound`: M = phiTop として p(seq (h − 1)) + 8 + amt₁ < 256。
9. フィールドなしの `SurfaceFrames.OnFrames.stopAt`: その場合 A（`Q` のあとの補正で left16(Q) + 256 ≤ pixel16(Q) + amt₁）は起きません。`OnFrames.clampFarAt` がこの不等式を与え、`placeQ` と `placeBound` が p(Q) + amt₁ < 256 を与えるからです。

**フィールド.**

* なくなったもの: `OnFrames.moves`（中身は `Moves.stop` だけ）、`OnFrames.endKeep`。
* 新しいもの: `OnFrames.placeAll : ∀ j, 1 ≤ j → j + 1 < g → PlaceB(seq j)` と `OnFrames.lockAll : ∀ j, 1 ≤ j → j + 1 < g → lock(seq j) = 0`。どちらも 1 つの状態（数えるフレームの終わり）の条件です。
* `placeAll` は `endKeep` より多くを求めます。`endKeep` は thr1 ≤ pfs を仮定に持つ `PlaceB` でした。`placeAll` はしきい値より下でも求めます。`endKeep` は定理 `endKeep_of_placeB` になりました。`lockAll` は新しいものです。操作開始では定理です（下）。
* それでこのラウンドはフィールドを 1 つ（`Moves.stop`）なくし、1 状態のフィールド 2 つで少し多く求めます。`platNo` は残ります。`OnFrames.cancelAtZ` が使い、`phiStep` が `cancelAtZ` を使います。

操作開始（`seq 0`）では同じことが定理です。`Start` が位置のバイトとスクロールのロックを持ち（`scrollBytes`、`Start.scrollB`。行から）、`numbersCheck` が `B.m` で `PlaceB` が成り立つこと、ロックが 0 で Φ(B.m) ≤ phiTop であること、phiTop + 8 + amt₁ < 256 であること、`StopParts.checkAll` を確かめます。`AreaRun` がそれらを持ちます（`sa`、`place₀`、`lock₀`、`phi₀`、`phiT`）。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません。しきい値、量、押し戻しの値は `ScrollRule.places`、`ClampSide.amt`、`PushTimer.pushT` がコードから読みます。

**証明.**

* タイマー（`side_fall`）。`SideBound.side_cutS` は、`SideBound` の歩き 1 がその値を確かめるとき、タイマーの 1 つの値について 1 減ることを証明します。第 42 ラウンドは 0 と t だけを確かめていました。`StopParts.checkAll` は 0 から t までのどの値でも確かめ、`side_fall` は始めの値 s の確認を使います。
* スクロール（`scroll_exact`）。量を追った `ScrollRule.scroll_of_facts` の証明です。スクロールの処理は、許されるときは左端に Y を足し、許されないときは左端を保ちます。検査はこれまでどおり `ScrollRule.check` です。
* `Q` でのピクセル（`move_xsG`）。移動の桁の事実（`xsCheck`）から: X が 1 から 128 のとき X は高々 8 で、そうでないとき移動は右へ進んでいません。
* 1 つのフレーム（`phiStep`）。`OnFrames.frameAtQ` により: `Q` では左端は `a` のもの、位置のバイトとロックは `a` のもの、s(Q) = decT(s(a))。`b` では左端は `Q` のもので、許されるときは Y だけ動きます。s(b) は s(Q) か、押し戻しがあれば t です。`OnFrames.followPos`（フレームは `hstep` に従う）により P(b) = P(Q)。それで
  * s(Q) ≥ 1: スクロールはなく、p(Q) ≤ p(a) + 8 で s(Q) = s(a) − 1。それで Φ(b) ≤ Φ(a)。
  * s(Q) = 0 で許されない: p(b) = p(Q) ≤ p(a) + 8。X が範囲の外（p(Q) ≤ p(a)）か、pfs < thr1 で、そのとき `PlaceB` が p(a) < thr1 を与えます（p(a) ≤ M < 256）: Φ(b) < thr1 + 8 ≤ M。
  * s(Q) = 0 で許される: 左端は X か X − 1 動くので、p(b) = p(a) か、thr2 より下で p(a) + 1（ふたたび `PlaceB`）: Φ(b) ≤ M。
  * 終わりの押し戻し（s(b) = t）: そのときは `Q` のあとでマリオがずっと右にいて補正が走った（`cancelAtZ`、`clampFarAt`）。これは p(Q) ≤ M + 8 < 256 − amt₁ が除きます。そうでなければマリオは `Q` で左端かその左にいて、Φ(b) ≤ 0 + 8·t ≤ M。
* フレームの列（`phiAll`）。フィールド `lockAll`、`placeAll` と操作開始での事実を使った、操作開始からの帰納法です。
* 呼び出すもの。`stopAt`、`movesAt`、`one_of_frames`、`vert_of` は、前のフレームでの `Follow` の代わりに限り `p(seq (j − 1)) + 8 + amt₁ < 256` を取ります。`quiet_upto` と `surface_of_frames` がそれを `placeBound` で求めます。

**測ったもの.**

| 検査 | 何を | 結果 |
|---|---|---|
| `stop-parts-check` | タイマーのそれぞれの値での `SideBound` の歩き 1、`StopParts.checkAll`、`ScrollRule.check`、`B.m` での `numbersCheck` の新しい項 | 終了コード 0: 17 の歩き（タイマー 0 から 16）はどれも true で 0.7 秒、`checkAll` は true（12.8 秒）、`ScrollRule.check` は true（2.2 秒）。`B.m` で `PlaceB` は true、ロックは 0、Φ = 56 ≤ phiTop = 128、phiTop + 8 + amt₁ = 152 < 256（amt₁ = 16） |
| `surface-frames-check FM2 200` | 操作中で終わる数えるフレームのそれぞれの終わりでの `placeAll` と `lockAll`（FAILS）。Φ が phiTop を超えて始まるフレーム（測っただけ: `hstep` に従うフレームのあとでだけ定理） | 終了コード 0: `numbersCheck` は true。8 つの組（数えるフレーム 239,510）で `placeAll` と `lockAll` に反するフレームはなく、どの行も `Moves 0 []`（`movesScan` の条件。`stop (a theorem)` を含む）。Φ が phiTop を超えて始まるフレーム: 5、3、1,275、3,174、50、220、5,891、38,308（Φ の最大 241、240、242、247、239、239、206、205）。測っただけ: `phiAll` が Φ を抑えるのは操作開始から `hstep` に従うフレームだけのあとで、プログラムは `Follow` を確かめない。押し戻しの直後はタイマーが t なので Φ = p + 8·t = p + 128 で、p > 0 なら phiTop を超える |
| `edge-real FM2 256` | 画面の左端へのフレームでの `placeAll`、`lockAll` と定理 `endKeep`（FAILS） | 終了コード 0: 5 つの組（137,955 フレーム）で `placeAll`、`lockAll`、`endKeep` に反するフレームはない。失敗する条件は、きれいでないフレームの `stored speed` と `after` だけ（これらは求めない）で、数は第 45 ラウンドと同じ |

**ここで証明していないこと.**

* `platNo`（[敵の枠の種類を追う歩き](e-2-10-3-37-EnemyKinds-ja.md)は 6 つの敵の枠の種類の不変条件を試しました。表が大きすぎます）。
* `placeAll` と `lockAll`（第 48 ラウンド: どちらも定理 `OnFrames.placeAt` と `OnFrames.lockAt`。1 状態と 1 命令の新しいフィールドから: [スクロールの処理のあと、操作中のフレームはスクロールのロックを立てない](e-2-10-3-38-LockWalk-ja.md)、[操作中のフレームの終わりの位置のバイト](e-2-10-3-39-PlaceWalk-ja.md)）。1 つ目は、しきい値の仮定を除いた前の `endKeep` です。証明には、そのようなフレームで位置のバイトへの最後の書き込みがマリオの位置を書き、それがピクセルと左端の最後の変化のあとであることが要ります。2 つ目には、数えるフレームのどれもスクロールのロックを立てないことが要ります（第 43 ラウンドは、ロックを立てるのは `PlayerHole` とタッチだけと見つけました）。どちらも測ったどのフレームでも成り立ちました（上）。

**ファイル:** 新しい `Theorems/StopParts.lean`。`Theorems/MoveScroll.lean`（`xOK_of_pos`、`pix_of_xsG`、`move_xsG`）。`Theorems/SurfaceFrames.lean`（`placeOf`、`phiOf`、`PlaceB`、`placeBB`、`phiTop`、`endKeep_of_placeB`、`scrollBytes`、`Start.scrollB`、`OnFrames.placeAll`、`OnFrames.lockAll`、`Moves.moveQM`、`OnFrames.scrollX`、`OnFrames.frameAtQ`、`OnFrames.followPos`、`OnFrames.phiStep`、`OnFrames.phiAll`、`OnFrames.placeQ`、`OnFrames.placeBound`、`numbersCheck`、`Numbers`、`AreaRun`。`Moves` と `OnFrames.moves` は除いた）。`Main.lean`: コマンド `stop-parts-check`、`surface-frames-check` と `edge-real` の数。
