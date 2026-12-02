[← Back](README-ja.md) | [English](f-6-17-27-PoleSaved.md) | [Japanese](f-6-17-27-PoleSaved-ja.md)

# ブロックのオブジェクトの保存された行と下位バイト: 残るのは絶対アドレスと添字を通す書き込みだけ

43 回目のラウンド（[ブロックのオブジェクトがブロックのバッファに書くときはブロックのバッファの列を書かない](f-6-17-26-PoleUpd-ja.md)）は、ブロックのオブジェクトの保存された 4 つのバイト（2 つのオブジェクトのそれぞれの、保存された行とポインタの保存された下位バイト）が、命令から命令へ、フレームからフレームへ、許される値を保つこと（`PoleUpd.InvU`）を証明しました。条件は、頭の 2 つの保存のほかに、添字かポインタを通す書き込みがそれを書かないこと（`PoleUpd.KeepU`）です。`InvU` があれば、フィールド `bKeep` は `BlockObjMT_Updater` の書き込みで求められません。`KeepU` は証明していませんでした: 歩きはそれらの書き込みをまったく調べていませんでした。

このラウンドでは、歩きがそれらを調べます。ポインタを通す書き込みと、ゼロページと添字を通す書き込みでは、状態が許すどの書き込み先も、保存された各バイトを外れることを求めます。エリアの解析の列の書き込みでは、その書き込み先を知る `PoleBcol` の歩きがそれを求めます。`KeepU` で残るのは新しい条件 `PoleUpd.KeepA` です: 絶対アドレスと添字を通す書き込みだけです。これはまだ証明していません。なのでフィールド `bKeep` はこれでは狭めません。`KeepU` と同じく、`PoleJoin.Run.invUAll` の仮定だけです。

## 言葉

```
m            = フレームの始めの機械、i はその入力、tr(k) := trace(m, i, k) はその k 番目の命令
S            = 保存された 4 つのバイト: yS(0), yS(1), lS(0), lS(1)        （PoleUpd.uI。書き込むルーチンの 2 つの読み込みから読む RAM のバイト）
saves        = 頭の 2 つの保存: PlayerHeadCollision の yS と lS への STA abs,X
farStore(x)  = x での S の PoleKeepFar.farStore: x の書き込みは、どの添字でも S に届かない基点からの絶対アドレスと添字を通すものか、
               ゼロページと添字を通すもの（S はゼロページより先）
absW(op)     = op は絶対アドレスと添字を通して書く   （PushTimer.absWOps: abs,X の STA、INC、DEC、ROR と abs,Y の STA）
pSt          = エリアの解析の列の書き込み（PoleNear の `near.store`）
resV(pc, op) := absW(op) ∨ pc = pSt                                       （PoleUpd.resV）
missT(s, A)  = 抽象の状態 A が許すどの書き込み先もバイト s を外れる        （PoleNear.missT）

KeepU(x) := ¬farStore(x) → pc(x) ∉ saves → ∀ t, wTarget(x) = some t → t < 0x2000 → t mod 2048 ∉ S          （43 回目）
KeepV(x) := ¬farStore(x) → pc(x) ∉ saves → resV(pc(x), op(x)) → ∀ t, wTarget(x) = some t → t < 0x2000 → t mod 2048 ∉ S
KeepA(x) := ¬farStore(x) → pc(x) ∉ saves → absW(op(x))        → ∀ t, wTarget(x) = some t → t < 0x2000 → t mod 2048 ∉ S
```

`KeepU → KeepV → KeepA`（`PoleUpd.keepV_of_U`、`PoleUpd.keepA_of_V`）: どれも前のものより少なく求めます。

## 主張

`PoleUpd.okW_spec`、`upd_frame`、`inv_frame`、`invU_frames`、`invU_all`: 43 回目と同じで、`KeepU` のかわりに `KeepV` です。歩きの状態でのステップは、その命令が `KeepV` を満たせば `InvU` を保ちます。

`PoleBcol.frames_bcol`（結論の部分が 1 つ増えた）: 触るフレームより前の各フレームの解析の書き込み `pSt` で、

```
pc(tr k) = pSt  →  StoreRing(tr k) ∧ NoW_B(tr k) ∧ NoW_ctl(tr k) ∧ ∀ s ∈ sv, NoW_s(tr k)
```

ここで `sv`（`PoleBcol.Bc.sv`。`PoleUpd.uI` が `S` を見つけるのと同じように ROM から見つける）は保存されたバイトを持ちます。`NoW_s(x)` は、x の添字かポインタを通す書き込みの書き込み先 `t < 0x2000` で `t mod 2048 = s` のものはない、ということです。チェック `PoleUpd.dCheck` は `S ⊆ sv` も求めます（`PoleUpd.dCheck_sv`）。

`PoleUpd.keepV_of_A`: `KeepA(x) ∧ (pc(x) = pSt → ∀ s ∈ S, NoW_s(x)) → KeepV(x)`。

`PoleUpd.invU_allA`: 触るフレームまでのフレームの各命令で、フレームのルーチン、モード、タスクをアドレスで書く最初の書き込み（`CtlStore`）までは `InvU`。次とチェック `FrameKeep.keepCheckOf`、`PoleUpd.dCheck`、`PoleBcol.bcolCheck` から（tr_n k := trace(all n, inp n, k)）:

```
InvU(seq 0) ∧ (∀ n < ix g, InvS(all n)) ∧ keepB ∧ (∀ n < ix g, ∀ k, KeepA(tr_n k)) ∧ BInv(seq 0)
  ∧ (∀ n < ix g, ∀ k, frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ pSt → NoW_B(tr_n k))
  →  ∀ n < ix g, ∀ k, (∀ j < k, ¬CtlStore(tr_n j)) → InvU(tr_n k)
```

`PoleJoin.Run.invUAll`（新しい仮定 `hcB`、`hIB`。`hK` は `KeepU` のかわりに `KeepA` を求める）: ルートの地上の走りで同じこと。上の最後の前提は `Run.bNoW` です。ルートはまだ `Run.invUAll` を使いません。

## 証明

`PoleUpd` の歩きのテスト `okW` は各状態で求めていました: ステップが保存されたバイトを書かない（`StepWrites.keepOK`）、または命令が頭の 2 つの保存のほかの添字かポインタを通す書き込み、または `X` をその値に分けて、どの次の状態も、書きうる保存されたバイトに許される値だけを持つ。2 つ目の場合は、いまは `resV(pc, op) ∨ ∀ s ∈ S, missT(s, A)` も求めます。`okW_spec` で、`missT` の場合は状態から `NoW_s` が出ます（`PoleNear.noW_of_missT`）。`resV` の場合は機械の `KeepV` を使います。

解析の書き込みで、`PoleBcol` のテスト `missS` は、知られた書き込み先が `B` でも制御バイトでもないことをもう求めていました。いまはそれが `sv` にないことも求めます。`invU_allA` は解析の書き込みでの `KeepV` を `frames_bcol` と `dCheck_sv` から、ほかでは `KeepA` から得て、それから `invU_all` です。

循環はありません: `frames_bcol` は `Run.bNoW`（フィールド `bKeep`、`PoleUncut` と `PoleUpd` の歩き）を使います。`Run.bNoW` は機械の `InvU` を使いません（機械が `InvU` を持たないところでは `bKeep` を求めます）。

## `KeepA` を証明しないわけ

頭の 2 つの保存のほかのどの書き込みでも `okW` を求める歩き（`pole-keep saved probe`）は、19 か所で 449 回失敗します（43 回目のテスト: 22 か所で 3,102 回）。解析の列の書き込みのほかのポインタを通す書き込みは、どれも通ります。43 回目に決まらなかった `ErACM`、つるの書き込み、`HandleEToBGCollision` の書き込みも入ります: そのどれでも、状態が許すどの書き込み先も保存されたバイトを外れます。19 か所は次です:

| 書き込み | 場所 | 歩きが知らないこと |
|---|---|---|
| 2 つの画面のバッファへ、バッファのオフセットを添字にして | 9: `ClrGetLoop`、`GameTextLoop`、`EndGameText`、`RenderAreaGraphics`、`AttribLoop`、`GetBlankPal`、`RemBridge`、`SetupNums`、`UpdateNumber` | オフセットはフレームをまたいで生きるバイト。フレームの始まりの画面の更新は、描いたバッファだけを空にする。制御バイト 6 で終わるフレーム（解析の描画のタスク）では、1 つ目のバッファはそのバイトを保つので、そのオフセットはいくつかのフレームにわたって増える |
| 敵の表へ、オブジェクトのスロットを添字にして | 8: `CheckpointEnemyID`、`InitHammerBro`、`InitShortFirebar`、`InitDropPlatform`、`RunNormalEnemies`、`EraseEnemyObject`、`LargePlatformCollision`、`CMBits` | `X` を知らない: 歩きはプレイヤーと敵が使うルーチンの呼び出し元の上で `X` を合わせる（たとえば `PlayerBGCollision` から戻ったあと） |
| つるの表へ | 1: `NextVO` | `Y` を知らない |
| 解析の列の書き込み | 1 | `PoleUpd` の歩きは `B` を追わない。`PoleBcol` の歩きがこれを決める（上） |

探索は 70 秒、4.2 GB、108,243 個のキーでした。画面のバッファのオフセットの上限には、いくつかのフレームにわたる解析のタスクの周期が要ります。敵の書き込みには、共通のルーチンを通して `X` を保つことが要ります。どちらも残します。

## 測ったこと

ROM で（ネイティブで、機械にほかの仕事があるとき）:

| チェック | 結果 | 時間、メモリ |
|---|---|---|
| 新しいテストでの `PoleUpd` の歩きの探索（`pole-keep upd check`） | 失敗 0、141,181 個のキー | 101 秒 |
| `dCheck`（`pole-keep upd check`） | true | 117 秒。探索とチェックで 4.3 GB |
| 保存されたバイトのテストを足した `bcolCheck`（`pole-keep bcol`） | true: 32 個の片、それぞれ約 47,000 状態、失敗 0 | 227 秒、0.5 GB |
| 頭の 2 つの保存のほかのどの書き込みでも `okW` を求める歩き（`pole-keep saved probe`） | 19 か所で 449 回の失敗（上の表） | 70 秒、4.2 GB |
| 全体の `prove.py` でのプライベートな `Proof.PoleUpd` | できた | 138 秒 |
| プライベートな `Proof.PoleBcol` | できた | 256 秒 |
| プライベートな `Proof.PoleJoin` | できた | 225 秒 |

`pole-keep parser FM2 96`（exit 0）:

| | TAS | 900–1089 のランダム | 最初の操作からのランダム |
|---|---|---|---|
| 地上で操作中のフレームの始まり | 608 | 14,318 | 25,980 |
| そのうち `InvU` がないもの | 0 | 0 | 0 |
| `KeepA` の書き込み（絶対アドレスと添字を通し、`farStore` で決まらず、保存でない） | 16,457 | 202,556 | 266,639 |
| その場所 | 40 | 39 | 40 |
| そのうち保存されたバイトを書くもの | 0 | 0 | 0 |

試しのテストでは、歩きは上の表の 18 か所のほかのそのような場所を、添字の範囲で決めます。`KeepA` はそのすべてで、1 つの命令の条件として求めます。

## フィールド

このページでフィールドを足すことも、なくすことも、狭めることもしません。`KeepA` は、`KeepU` と同じく、`PoleUpd.invU_allA` と `PoleJoin.Run.invUAll` だけの仮定です。これは、機械が `InvU` を持たないところの書き込むルーチンの書き込みで `bKeep` が何も求めないことを示しません: `invU_allA` は解析の書き込みでの `KeepV` を `PoleBcol.frames_bcol` から得て、`Run.invUAll` はそれに `Run.bNoW` を渡し、`Run.bNoW` はちょうどそのところでフィールド `bKeep` を使います（循環）。`bKeep` を使わない形は、`KeepV` をもつ `PoleUpd.invU_all` です。

変わったシグネチャ: `PoleUpd.okW_spec`、`upd_frame`、`inv_frame`、`upd_frames`、`invU_frames`、`invU_all`（`KeepU` のかわりに `KeepV`）。`PoleBcol.store_miss`、`live_stepB`、`frame_of_walkB`、`frame_bcol`、`frames_bcol`（結論の部分が 1 つ増えた）。`PoleJoin.Run.invUAll`（`hcB`、`hIB`、`hK : KeepA`）。`route_1_1`、`Run.bNoW`、`Run.ctlR`、`Run.ctl6` は変わりません。

## 46 回目のラウンド

`KeepA`（45 回目からフィールド `keepA`）は、ブロックのオブジェクトのオフセットが 0 か 1 で、プレイヤーの番号が 0 で始まるフレームでは、2 つの画面のバッファとつるの表への書き込みでだけ求められます: プレイヤーの番号を知り、敵のスロットを分ける歩きが、敵の表を片づけます（[敵の書き込みはブロックのオブジェクトの保存されたバイトを書かない](f-6-17-30-PoleEnemy-ja.md)）。

## 証明していないこと

* `KeepA`: `farStore` で決まらず、頭の 2 つの保存でもない、絶対アドレスと添字を通す書き込みは、保存されたバイトを書かない。測った走りでは、そのような書き込みが保存されたバイトを書くことはありません（測ったこと）。
* なので `bKeep` は、機械が `InvU` を持たないところの書き込むルーチンの書き込みで、まだ求められます。

45 回目（[保存されたバイトとブロックのバッファの列を、いっしょに追う](f-6-17-29-PoleUpdRun-ja.md)）: 循環はなくなりました。`PoleUpdRun.joint_frame` は `InvU` と `PoleBcol` の歩きの事実を命令ごとにいっしょに証明するので、`PoleJoin.Run.invUAll` はもう `Run.bNoW` を使いません。`bKeep` は更新ルーチンの書き込みから離れたところでだけ使います（`Run.bKeep3`）。`KeepA` はいまフィールド `keepA` です（各フレームのルーチン、モード、タスクの最初の書き込みより前で求める）。`bKeep` は、更新ルーチンの書き込みでは、`InvU` と `BInv` の両方では始まらないフレームでだけ求めます。`KeepA` そのものはまだ証明していません。

**ファイル。** `Theorems/PoleSaved.lean`（新しい: `KeepA`、`keepA_of_V`、`keepV_of_A`、`invU_allA`）。`Theorems/PoleUpd.lean`（`resV`、`okW`、`KeepV`、`keepV_of_U`、`dCheck`、`dCheck_sv`）。`Theorems/PoleBcol.lean`（`Bc.sv`、`svOf`、`missS`、`frames_bcol`）。`Theorems/PoleJoin.lean`（`Run.invUAll`）。`Main.lean`（`pole-keep saved probe`、解析の 44 回目の数）。
