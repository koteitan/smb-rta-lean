[← Back](README-ja.md) | [English](e-2-10-3-35-PlatformOff.md) | [Japanese](e-2-10-3-35-PlatformOff-ja.md)

# 足場の処理が走らなければ、マリオを動かした押し戻しはそのフレームの最後の押し戻し

第 44 ラウンド（[マリオを動かした押し戻しのあと、押し戻しがもう一度走るのは足場との横の当たりからだけ](e-2-10-3-34-PushPlatform-ja.md)）は、フィールド `Moves.stop` を 2 種類のフレームで求めます（`ClampPlace.UndoP`）。スクロールの処理の呼び出し `Q` のあとで補正が走り、そこでマリオが画面のずっと右にいるフレームと、マリオを動かした押し戻しの呼び出しのあとで足場との横の当たりから押し戻しがもう一度走るフレームです。ここでは 2 つ目の種類をなくします。代わりに 1 命令の条件をフィールド `OnFrames.platNo` として置きます。`Q` からフレームの終わりまで、どの命令も足場の処理（`RunLargePlatform`、`RunSmallPlatform`）の入口にありません。敵の処理がこれらを走らせるのは、足場を持つ敵の枠のためだけで、1-1 には足場がありません。

**主張（第 45 ラウンド）.** 次のように書きます。

```
Q = trace k      スクロールの処理の呼び出し（PlayerSubs）。プレイヤーの処理に来てから最初のもの。b = フレームの終わり
s(m)             m での横の当たりのタイマー。t = 押し戻しの値（PushTimer.pushT、16、押し戻しのコードから読む）
pushes(n)        入口 n での押し戻し自身の判定: この呼び出しがマリオを動かすとき true
PlatNo(m)  :=  pc(m) ≠ RunLargePlatform  ∧  pc(m) ≠ RunSmallPlatform
UndoC(k)   :=  ∃ n ≥ k、フレームの中、pc(n) = 補正の入口
UndoF(k)   :=  UndoC(k)  ∧  left16(Q) + 256 ≤ pixel16(Q) + amt₁          （amt₁ = 右の補正の量、16 px）
```

1. `PlatformOff.none_after`: 操作中の `m` からの 1 つのフレームを、`PushPlatform.plat_after` の仮定で考えます。フレームは `kq` で `Q` に来ます。`kq` からはどの命令も `PositionKeep.PosW` と、タイマーに届きうる書き込みでの `PushTimer.SideW` と、`PlatNo` を満たし、s(Q) < t です。このとき、s(r) = t のフレームの命令 `r ≥ kq` のどれと、フレームの `n ≥ r` のどれでも

```
s(n) = t   ∧   pc(n) ≠ 押し戻しの入口
```

2. `PlatformOff.cancel_frameZ`: `PushPlatform.cancel_frameP` の仮定と、`Q` からの `PlatNo` のもとで

```
P(b) = P(Q)  ∧  s(b) = t   →   UndoC(k)
```

3. `SurfaceFrames.OnFrames.cancelAtZ`: タッチの前の数えるフレームのそれぞれでの `cancel_frameZ`。フィールド `platNo` を使います。

**フィールド.**

* 新しいもの: `OnFrames.platNo : ∀ j, 1 ≤ j → j < g → ∀ k n, arr(j) ≤ k → k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → PlatNo(trace n)`。
* 狭めたもの: `Moves.stop` は `ClampPlace.UndoP(k)` の代わりに `PlatformOff.UndoF(k)` を仮定に取ります。`UndoF` は `UndoP` の 1 つ目の場合なので、フィールドが求めるものは減ります。`UndoP` の 2 つ目の場合（足場との横の当たりからの 2 度目の押し戻し）はもう求めません。
* 新しいフィールドは、置き換えた場合より弱くはありません。これは数えるフレームの `Q` のあとのどの命令でも求めます。前の場合は 2 度目の押し戻しのあるフレームでだけ求めていました。ただしこれは 1 命令の条件で、ゲームについて簡単なことを言います。足場の処理は走りません。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません。`RunLargePlatform` と `RunSmallPlatform` は記号です（逆アセンブルのラベルから）。

**`hstep` に従うフレームのあとのフィールド `moves`（第 45 ラウンド）.** フィールド `moves`（中身は `Moves.stop` だけ）を使うところは 2 つです。`hstep` に従わない最初のフレーム `h` での `one_of_frames`（`surface_of_frames`）と、`J` より前のフレームでの `quiet_upto` と `vert_of` です。どちらでも、その前のフレームはどれも `hstep` に従います。それでフィールドはそこでだけ `Moves` を求めます。

```
moves : 1 ≤ j ≤ T,  j < g,  Clean(seq (j − 1)),  (∀ i, 1 ≤ i < j → Follow(inp i, seq (i − 1), seq i))   →   Moves(seq (j − 1), fm j, pad j, arr j)
```

`OnFrames.stopAt`、`OnFrames.movesAt`、`one_of_frames`、`vert_of` が新しい仮定を取り、`quiet_upto` と `surface_of_frames` がそれを与えます。フィールドが求めるものは前より減ります。`hstep` に従うフレームはモデルの位置とモデルの速さで終わります。押し戻しは速さを 0 にしてマリオを 1 px 動かすので、そのようなフレームに押し戻しはありません（理由として。下の証明が使うのは横のタイマーだけです）。それで `Moves.stop` を求めるのは押し戻しのないフレームのあとだけで、残るもの（`UndoF`: `Q` のあとの補正で、マリオが左端から 240 px 以上右にいる）には、押し戻しのないフレームの上での画面の上の位置の限りだけが要ります。この限りに地図の壁は要りません。

**証明.**

* 歩き（`walkZ`、検査 `checkZ`）。第 44 ラウンドの歩き（`PushPlatform.walkKY`: `Q` からフレームの終わりまでの TaintRun の抽象機械で、タイマー s を追うもの）に 2 つの変更を加えたものです。
  * 足場の処理の入口で道を止めます（`cutZ`）。`PlatNo` により機械はそこに来ません。表も同じ止め方で探します（`zCfg`）。それで表には、足場の処理からしか来ない状態がありません。
  * 押し戻しの入口では、状態が s を追っていることを求めます（`pushNone`）。第 44 ラウンドは、s を追っているか `SideC` の次の命令に戻ることを求めていました。
* 機械の上（`none_after`）。第 44 ラウンドの `plat_after` と同じです。`Q` からのフレームのどの命令も、歩きの生きた状態が覆います。s を追う生きた状態では s = s(Q) < t なので、s = t の命令では生きた状態は s を追っていません。そこからは s を追う生きた状態はなく、その状態は s = t を知っていて、`pushNone` により押し戻しの入口にはいません。
* フレーム（`cancel_frameZ`）。`PushPlatform.cancel_frameP` と同じく背理法で、ピースの鎖 `PushCancel.cancel_end` を使います。`Q` のあとで補正が走らなければ、マリオを動かす押し戻しの呼び出しは s = t で戻り、そのあとに押し戻しの入口は来ません（`none_after`）。それで位置は終わりまで変わらず、P(b) = P(Q) に反します。

**測ったもの.**

| 検査 | 何を | 結果 |
|---|---|---|
| ネイティブのテスト（スクラッチ） | `checkZ`（表の上の歩きと、フレームの始めからの鎖） | true: 表の状態は 7,117（第 44 ラウンドの `checkY` は 8,079）、押し戻しの入口の状態は 0、歩きに失敗する状態は 0、失敗する始まりは 0 |
| `surface-frames-check FM2 200` | `Q` から足場の処理の入口に命令があるフレーム（`platNo` に反するもの）。定理を検査にしたもの（`pushNone (a theorem)`: 2 度目の押し戻しは足場の処理が走るところだけ）。狭めたフィールド（`stop`） | 8 つの組のどれでも 0（数えるフレーム 239,510）: `platNo` に反するフレームはなく、`pushNone (a theorem)`、`stop`、`stop of round 44` に反するフレームもなく、場合 A の仮定と `UndoF` を持つフレームも 0。ほかの出力は第 44 ラウンドと同じ |
| `surface-frames-check FM2 200` | 数えるフレームの始めの位置 p = pixel16 − left16 と Φ = p + 3·s。s ≤ 1 でロックが 0 で、位置のバイトが p の 256 の剰余でない終わりのフレーム | そのようなフレームは 8 つの組のどれでも 0。数えるフレームの始めの p の最大: 113、112、118、120、112、112、111 px、階段のまわりの書き換えた状態で 158 px。Φ の最大: 161、160、162、167、159、159、126、158。これは押し戻しのあるフレームのあとも含め、数えるフレームの全部についての値。ロックが 0 でない状態で始まる数えるフレームはない（第 37 ラウンドの数、8 つの組で 0） |

**ここで証明していないこと.**

* `platNo`。証明には、フレームをまたいだ敵の枠の種類の限りが要ります。敵の処理が足場の処理を走らせるのは、種類が足場の枠のためだけです。種類はレベルの敵のデータ（そのポインタとオフセットで読む）と、種類を書くほかのコード（パワーアップ、旗、まとまった敵、連続出現）から来ます。それで証明には、`AreaInv` がエリアのデータのポインタを追うように敵のデータのポインタとオフセットを追い、種類を書くどの書き込みでも値を確かめる歩きが要ります。
* `hstep` に従うフレームのあとの `UndoF` のフレームでの `Moves.stop`（測ったフレームは 0）: `Q` のあとで補正が走り、マリオは画面の左端から 240 px 以上右にいます。1 フレームは `Q` までにマリオを高々 3 px 動かすので、そのようなフレームは左端から 237 px 以上右で始まります。押し戻しのあるフレームの上では位置は増えることがあります（押し戻しは 16 フレームの間スクロールを止め、階段の段ごとの押し戻しは足し合わさることがあります）が、フィールドを求めるのは押し戻しのないフレームのあとだけです。そこではポテンシャルが位置を抑えます。p(m) = pixel16(m) − left16(m)、s(m) を横のタイマーとし、Φ(m) = p(m) + 3·s(m) と書きます。`hstep` に従うフレームでは
  * タイマーが走っている間（`Q` で s ≥ 1）画面はスクロールせず、位置は動き（高々 3 px）だけ増え、タイマーは 1 減ります: Φ は増えません。
  * タイマーが 0 でロックが 0 のとき、スクロールは左端を動きの分だけ動かす（位置のバイト ≥ thr2）か、動きより 1 少なく動かす（thr1 ≤ 位置のバイト < thr2）か、動かしません（位置のバイト < thr1、または右への動きがない）: 位置は変わらないか、thr2 まで 1 増えるか、thr1 + 3 より小さいままです（thr1、thr2 はスクロールの処理の 2 つのしきい値、`ScrollRule.places`）。
  * それでそのようなフレームのどれでも Φ(seq i) ≤ max(Φ(seq 0) + 3, thr2 + 3) で、`hstep` に従わない最初のフレームでは、マリオは `Q` で左端から高々 max(Φ(seq 0) + 6, thr2 + 6) px 右にいます。Φ(seq 0) < 234 なら 240 より小さくなります。
  証明に要る部品: タイマーが 16 までのどの値でもプレイヤーの処理までにちょうど 1 減ること（`SideBound.side_cutS` が証明するのは 0 と 16 だけ）。スクロールのちょうどの量（`ScrollRule.scroll_call` が証明するのは Y ≤ X だけ）。横のタイマーが 1 以下でロックが 0 のときはいつも、フレームの終わりの位置のバイトが位置の 256 の剰余に等しいこと（フィールド `endKeep` は位置のバイトが 1 つ目のしきい値以上のときだけ求める）。数えるフレームのどれでもスクロールのロックが 0 であること（第 43 ラウンドは、ロックが失われるのは `PlayerHole` とタッチだけと見つけた。証明には縦のページが 2 より小さいことが要る）。`hstep` に従うフレームは、補正が走らなければ `Q` の位置と `Q` の横のタイマーを保つこと（`PushCancel.cancel_end`）。操作開始（`B.m`）での Φ（ムービーではそこで p = 56 px。`edge-real`）。前のフレームでのモデルからの `Q` の位置（`at_subs` は P(Q) = P(a) + 16·v(Q) を与えるが、`MovesAt` からで、`MovesAt` はフィールド `moves` そのものから作る）。測ったこと: s ≤ 1 でロックが 0 の数えるフレームの終わりではどれも位置のバイトが p の 256 の剰余で、数えるフレームの始めではどれもロックが 0（239,510 フレームで反するものは 0）。

**ファイル:** 新しい `Theorems/PlatformOff.lean`。`Theorems/SurfaceFrames.lean`（`OnFrames.platNo`、`Moves.stop`、`OnFrames.moves`、`OnFrames.cancelAtZ`、`OnFrames.stopAt`、`OnFrames.movesAt`、`one_of_frames`、`vert_of`、`quiet_upto`、`surface_of_frames`、`PlatformOff.checkZ` を足した `numbersCheck`、`Numbers.pzC`、`AreaRun.pz`。走査: `MovesScan.platRun`、`caseAUndoF`）。`Smbrta/Syms.lean` と `tools/smb-symbols.txt`: 記号 `RunLargePlatform`、`RunSmallPlatform`。`Main.lean`: `surface-frames-check` の 5 つの数。
