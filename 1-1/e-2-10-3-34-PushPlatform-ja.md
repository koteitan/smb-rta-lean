[← Back](README-ja.md) | [English](e-2-10-3-34-PushPlatform.md) | [Japanese](e-2-10-3-34-PushPlatform-ja.md)

# マリオを動かした押し戻しのあと、押し戻しがもう一度走るのは足場との横の当たりからだけ

第 43 ラウンド（[押し戻しをそのフレームで打ち消せるのは、補正か 2 度目の押し戻しだけ](e-2-10-3-32-PushCancel-ja.md)）は、フィールド `Moves.stop` を、スクロールの処理の呼び出し `Q` のあとで補正を走らせるフレームか、マリオを動かした押し戻しのあとでもう一度押し戻しを走らせるフレームでだけ求めます。ここでは 2 つ目の場合を狭めます。マリオを動かした押し戻しの呼び出しから戻ったあと、そのフレームでのあとの押し戻しの呼び出しは、どれも足場との横の当たり（`PlatformSideCollisions`。その押し戻しの呼び出しは `SideC` にある）から来ます。コードの上の理由: 背景との当たりは、1 回の走りで押し戻しを高々 1 回呼び、そのすぐあとで抜けます。これを ROM の上で歩きが確かめます。

**主張（第 44 ラウンド）.** 次のように書きます。

```
Q = trace k      スクロールの処理の呼び出し（PlayerSubs）。プレイヤーの処理に来てから最初のもの。b = フレームの終わり
s(m)             m での横の当たりのタイマー。t = 押し戻しの値（PushTimer.pushT、16、押し戻しのコードから読む）
ret(m)           入口 m での呼び出しの戻り先: スタックの 2 バイトに 1 を足したもの（ImpedePosition.returnPc）
platRet          SideC + 3: 足場との横の当たりの押し戻しの呼び出し（3 バイトの JSR）の次の命令
pushes(n)        入口 n での押し戻し自身の判定: この呼び出しがマリオを動かすとき true

UndoQ(k) :=  (∃ n ≥ k、フレームの中、pc(n) = 補正の入口)
           ∨ (∃ n₁ < n₂、k ≤ n₁、n₂ はフレームの中、pc(n₁) = pc(n₂) = 押し戻しの入口 ∧ pushes(n₁) ∧ ret(n₂) = platRet)
```

1. `PushPlatform.plat_after`: 操作中の `m` からの 1 つのフレームを、`PushCancel.keep_x` の仮定で考えます。フレームは `kq` で `Q` に来ます。`kq` からはどの命令も `PositionKeep.PosW` を満たし、タイマーに届きうる書き込みでは `PushTimer.SideW` を満たし、s(Q) < t です。このとき、s(r) = t のフレームの命令 `r ≥ kq` のどれと、フレームの `n ≥ r` のどれでも

```
s(n) = t   ∧   (pc(n) = 押し戻しの入口 → ret(n) = platRet)
```

2. `ImpedePosition.routine_returnT`（第 44 ラウンドの部分）: マリオを動かす押し戻しの呼び出しは、s = `Sites.tval`（押し戻しがタイマーに書き込む命令の前の命令のオペランド）で戻る。チェック `checkY` はそれが t であることを確かめる。
3. `PushCancel.cancel_end` は求めることが減りました（第 44 ラウンド）: マリオを動かした呼び出しの戻りより後、タイマーが `Sites.tval` の命令からの押し戻しの入口がないこと。
4. `PushPlatform.cancel_frameP`: `PushCancel.cancel_frame` の仮定で

```
P(b) = P(Q)  ∧  s(b) = t   →   UndoQ(k)
```

5. `SurfaceFrames.OnFrames.cancelAtP`: タッチより前のどの数えるフレームでも `cancel_frameP`（`OnFrames.cancelAt` と同じ）。

フィールド `Moves.stop` は狭まります。その前提 `UndoP(k)`（[左端より右では、スクロールの処理のあとの補正は画面の右の 16 px でだけ走る](e-2-10-3-33-ClampPlace-ja.md)）の 2 つ目の場合は `UndoQ(k)` の 2 つ目の場合で、`ret(n₂) = platRet` をもちます。第 43 ラウンドの 2 つ目の場合には `n₂` の呼び出し元の条件がありませんでした。前より求めることが少なくなりました。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません。`SideC` は記号（逆アセンブリのラベルから）で、チェックは ROM のそこに押し戻しの `JSR` があることを確かめ、タイマーの値は押し戻しのコードから読みます。

**証明.**

* 歩き（`walkKY`、チェック `checkY`）。TaintRun の抽象機械で、`Q` からフレームの終わりまで、`SideBound` の歩き 3 の表（s を追う、TaintRun のカウンタ）の上を、`PushCancel.checkX` と同じように歩きます。条件を 2 つ足します:
  * どの一歩でも: s を追っていない状態からは、s を追わない状態へ進む（`yOK`）。
  * 押し戻しの入口のどの状態でも: s を追っているか、スタックの戻り先の 2 バイトを知っていて、それが `platRet` を与える（`pushRetOK`）。
  `PushCancel.okJ` により、s を追わない状態は s を t と知っています。
* 機械の上で（`plat_after`）。`Q` からのフレームのどの命令も、歩きの生きた状態に覆われます（`coverKY`）。s を追う生きた状態では s = s(Q) < t です。だから s = t の命令では、生きた状態は s を追っていません。`r` からは一歩ごとの帰納法で: `n` の生きた状態は s を追わず、次の生きた状態も追わない（`live_stepKY`）ので s = t と知っていて、機械は `n + 1` で s = t です。押し戻しの入口 `n` では生きた状態は s を追わないので、`pushRetOK` により戻り先を知っていて、機械も同じ 2 バイトをもちます（`returnPc_of_retK`）。
* フレーム（`cancel_frameP`）。`PushCancel.cancel_frame` と同じく、背理法で、部分の鎖 `PushCancel.cancel_end` を使います。マリオを動かす押し戻しの呼び出しでは、戻り `r` で s(r) = `Sites.tval` = t（`ImpedePosition.routine_returnT`）。あとの押し戻しの入口 `n₂` は ret(n₂) = platRet（`plat_after`）で、`¬UndoQ(k)` がそれを除きます。だからそのあと押し戻しは走らず、位置は終わりまで保たれ、P(b) = P(Q) に反します。
* `ImpedePosition` のチェックは、マリオを動かす道でピクセルを足すところのタイマーを確かめ（切れ目 `c1`）、ピクセルとページの区間はそれを保ちます。

**測ったこと.**

| チェック | 内容 | 結果 |
|---|---|---|
| ネイティブのテスト（スクラッチ） | `checkY`（歩き 3 の表の上の歩きと、フレームの始まりからの鎖） | true、1.9 秒。表は 8,079 個の状態で失敗 0、スクロールの処理の呼び出しでのどの始まりも通る。表の状態のうち押し戻しの入口にあるのは 1 つで、タイマーを追っておらず、戻り先は `SideC` の次の命令 |
| ネイティブのテスト（スクラッチ） | 押す道のタイマーの値を確かめる `ImpedePosition.check` | true、0.6 秒。`Sites.tval` = `PushTimer.pushT` = 16 |
| ROM（スクラッチ） | 押し戻しの呼び出し | 3 つ: `SideC` の `JSR`（足場との横の当たり）、`JMP`（背景との当たりの足のチェック）、`JSR`（その横のチェック、`StopPlayerMove`） |
| `surface-frames-check FM2 200` | マリオを動かした呼び出しのあとで、足場との横の当たりから押し戻しがまた走るフレーム。定理のチェック（`pushPlat (a theorem)`）。狭めたフィールド（`stop`） | 239,510 フレーム（8 組）: マリオを動かした呼び出しのあとで押し戻しがまた走るフレーム 0、そのうち足場との横の当たりから 0。`pushPlat (a theorem)` と `stop` の失敗 0（exit 0） |

**ここで証明していないこと.** マリオを動かした押し戻しのあとで足場との横の当たりがもう一度押し戻すフレームでの `Moves.stop`（測ったフレームは 0）。この場合をなくすには、パート e のフレームで足場との横の当たりが走らないことを示します。それは足場をもつ敵のスロットについてだけ走るので、フレームをまたいだ敵のスロットの種類の限り（レベルの敵のデータと、種類を書くほかのコード）が要ります。補正の場合も残ります（[1-1-e-2-10-3-33](e-2-10-3-33-ClampPlace-ja.md)）。

**第 45 ラウンド.** この場合はもう求めません（[足場の処理が走らなければ、マリオを動かした押し戻しはそのフレームの最後の押し戻し](e-2-10-3-35-PlatformOff-ja.md)）。新しい 1 命令のフィールド `OnFrames.platNo`（スクロールの処理の呼び出しから、どの命令も `RunLargePlatform` や `RunSmallPlatform` の入口にない）のもとでは、このページの歩きをその入口で止めると、マリオを動かした押し戻しのあとで押し戻しの入口に来ません（`PlatformOff.none_after`）。`Moves.stop` は `ClampPlace.UndoP` の 1 つ目の場合 `PlatformOff.UndoF` を仮定に取ります。`plat_after` と `OnFrames.cancelAtP` は定理として残ります。

**ファイル:** 新しい `Theorems/PushPlatform.lean`。`Theorems/ImpedePosition.lean`（`Sites.tval`、切れ目 `c1`、`pixelCheck` と `pageCheck` の見張りのリスト、`run_bytesT`、`routineT`、`routine_returnT`）。`Theorems/PushCancel.lean`（`cancel_end` の仮定 `hnp`）。`Theorems/ClampPlace.lean`（`UndoP`、`undoP_of`）。`Theorems/SurfaceFrames.lean`（`OnFrames.cancelAtP`、`OnFrames.stopAt`、`PushPlatform.checkY` を入れた `numbersCheck`、`Numbers.pyC`、`AreaRun.py`。走査: `MovesScan.pushPlat`）。`Smbrta/Syms.lean` と `tools/smb-symbols.txt`: 記号 `SideC`。`Main.lean`: `surface-frames-check` の 1 つの数。
