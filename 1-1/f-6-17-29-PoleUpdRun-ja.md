[← Back](README-ja.md) | [English](f-6-17-29-PoleUpdRun.md) | [Japanese](f-6-17-29-PoleUpdRun-ja.md)

# ブロックのオブジェクトの保存されたバイトとブロックのバッファの列を、いっしょに追う

フィールド `bKeep` は、いくつかのポインタを通す書き込みで、その書き込みがブロックのバッファの列 `B` を書かないこと（`PoleBcol.BcR`）を求めます。44 回目のラウンドが残したそのうちの 2 つのところを、このラウンドは取り除きます:

1. 触るフレームでの `ErACM`（コインを消す書き込み）。44 回目は、触るフレームより前のどのフレームもそこに来ないことを示しました（[触るフレームより前のフレームはコインを消す書き込みに来ない](f-6-17-28-PoleErase-ja.md)）。触るフレームは残りました。フィールド `coinBuf` と `readC` がそれより前のフレームでしか求められていなかったからです。
2. 機械が `PoleUpd.InvU`（ブロックのオブジェクトの保存された行と下位バイトが許される値をもつ）をもたないところでの `BlockObjMT_Updater`（更新ルーチン）の書き込み。44 回目は `PoleUpd.KeepA` から `InvU` を証明しました（[保存された行と下位バイト](f-6-17-27-PoleSaved-ja.md)）が、`PoleBcol` の歩きを通してでした。それは `Run.bNoW` を必要とし、`Run.bNoW` はちょうどこのところで `bKeep` を使っていました: 循環です（44 回目の検証者）。

ここでは (1) は、`coinBuf` と `readC` を触るフレームでも、ルーチン、モード、タスクをアドレスで書く最初の書き込みまで求めることでします。(2) は、`InvU` と `PoleBcol` の歩きの事実をいっしょに証明する、フレームの命令についての 1 つの帰納法でします。こうすると、どちらも更新ルーチンの書き込みで `bKeep` を必要としません。`KeepA` はフィールド（`keepA`）になります。

## 言葉

```
tr_n(k)       := trace(all n, inp n, k)              フレーム n の k 番目の命令（all n = seq(a + n)、inp n はその入力）
noCtl_n(k)    := ∀ j < k, CtlStore(tr_n j) = false   k より前にルーチン、モード、タスクをアドレスで書く書き込みがない
noCtl≤_n(k)   := ∀ j ≤ k, CtlStore(tr_n j) = false
eSt           = ErACM の書き込み                                                        （PoleErase.eStOf）
uSt           = 更新ルーチンの書き込み: BlockObjMT_Updater の最初の STA (zp),Y          （PoleUpd.UP.st）
pSt           = エリアのパーサーの列の書き込み                                          （PoleBcol.Bc.store）
ColMap(m)     = コインの地図: ブロックのバッファにコインのタイルがない                  （PoleCoin.Coin.Q の PoleTileWalk.ColMap）
InvS(m)       = ブロックのオブジェクトのオフセットが 0 か 1                             （PoleOffset.InvS）
InvU(m)       = 保存されたどの行と下位バイトも許される値をもつ                          （PoleUpd.InvU）
BInv(m)       = B = （パーサーのページ · 16 + その列）mod 32、列 < 16                   （PoleBcol.BInv）
NoW_B(x)      = x での添字かポインタを通す書き込みは B を書かない                       （PoleBcol.NoW）
KeepA(x)      = x での、絶対アドレスと添字を通す書き込みで、farStore が片づけず、頭の 2 つの保存でないものは、保存されたバイトを書かない
                                                                                        （PoleUpd.KeepA）
ResidU(M,i,k) = 43 回目が残した bKeep のところ                                          （PoleUpd.ResidU）
Asked(M,i,k)  := noCtl≤(k) → pc(tr k) = eSt → ¬ColMap(M)                                （PoleErase.Asked、45 回目）
AskedU(M,i,k) := pc(tr k) = uSt → InvS(M) → noCtl(k) → ¬(InvU(M) ∧ BInv(M))             （PoleUpdRun.AskedU）
```

## 主張

**1. 触るフレームの最初のそのような書き込みまでの、コインを消す書き込み**（`PoleErase.frames_erase_pre`、`PoleErase.frames_eraseTo`）。`FrameKeep` の歩き（どのフレームも操作中に始まる）、`PoleErase` の歩き（`eCheck`）、フィールド `keep.cleanE` で:

```
ColMap(seq 0) ∧ (∀ n < ix g, ∀ k, noCtl_n(k) → BufAt(tr_n k) ∧ ReadC(tr_n k))
  →  ∀ n < ix g, ColMap(all n) ∧ ∀ k, noCtl≤_n(k) → frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ eSt
```

触るフレームより前のフレームにはそのような書き込みがない（`Frames.noStore`）ので、それらは 44 回目の `frames_eraseAll` です。触るフレームは地図で始まり（その前のフレームのステップ）、そのような書き込みで止まる `PoleErase` の歩きが、そこまでそれを覆います（`key_pre`、`pc_pre`: 44 回目の帰納法で、仮定をその命令より前でだけ求めるもの）。

**2. パーサーの書き込みまでの `PoleBcol` の歩き**（`PoleBcol.frame_bcol_pre`、`PoleBcol.frame_bcolF`）。`BInv` で始まるフレームで、パーサーの書き込み `d` では、`d` より前のどの命令も（パーサーの書き込みのほかは）`B` を書かなければ、書き込みの事実（リングの列、`B` でない、制御バイトでない、保存されたバイトでない）が成り立つ:

```
BInv(all n) → ∀ d, (∀ j < d, frame(tr_n j) = frame(all n) → pc(tr_n j) ≠ pSt → NoW_B(tr_n j)) → pc(tr_n d) = pSt →
  StoreRing ∧ NoW_B(tr_n d) ∧ NoW_ctl(tr_n d) ∧ ∀ s ∈ 保存されたバイト, NoW_s(tr_n d)
```

**3. 1 フレームで、`InvU` と `B` をいっしょに**（`PoleUpdRun.joint_frame`）。`InvS`、`InvU`、`BInv` で始まる、触るフレームまでのフレームで、最初のそのような書き込みより前の `KeepA` と、`hN`（更新ルーチンの書き込みで機械が `InvU` をもつような命令では、どの書き込みも `B` を書かない）があれば:

```
∀ d, noCtl_n(d) → InvU(tr_n d) ∧ ∀ j < d, frame(tr_n j) = frame(all n) → pc(tr_n j) ≠ pSt → NoW_B(tr_n j)
```

`d` についての帰納法で: `hN` は `d` での `InvU` から `d` での `NoW_B` を与えます。`d + 1` より前の `NoW_B` があれば、`PoleBcol` の歩きは `d` までの各パーサーの書き込みの行き先を知ります（主張 2）。なので、`d` までの各命令は `KeepA` を満たすところで `KeepV` を満たし（`PoleUpd.keepV_of_A`）、`PoleUpd` の歩きが `d + 1` での `InvU` を与えます（`PoleUpd.upd_frames`）。

`hN` は `PoleUpdRun.bNoW_I` です: 44 回目の `Run.bNoW` が 1 つの命令でしたこと（`PoleUncut`、`PoleUpd`、`PoleErase` の歩き）で、フィールド `bKeep` は、最初のそのような書き込みより前の `InvS` のフレームの更新ルーチンの書き込みから離れたところでだけ求めます（`hb3`。`Run.bKeep3`）。その書き込みでは `ResidU` は機械が `InvU` をもたないことを求め（`PoleUpd.notInv_of_residU`）、帰納法は `InvU` を与えます。

**4. フレームたち**（`PoleUpdRun.joint_frames`、`PoleUpdRun.invU_run`、`PoleUpdRun.askedU_none`）。`InvU(seq 0)`、`BInv(seq 0)`、どのフレームでも `InvS`、`keepA`、`keepB`、`coinBuf`、`readC`、`keep`、`hb3` で:

```
∀ n < ix g, InvU(all n) ∧ BInv(all n)
∀ n < ix g, ∀ k, noCtl_n(k) → InvU(tr_n k)
∀ n < ix g, ∀ k, pc(tr_n k) = uSt → noCtl_n(k) → ¬AskedU(all n, inp n, k)
```

触るフレームより前のフレームにはそのような書き込みがないので、主張 3 はそのフレーム全体を覆い、フレームは両方で終わります（`PoleBcol.frame_bcolF`、`PipeEntryRule.frame_trace`）。走りの上で: `PoleJoin.Run.invUAll`（操作の始めでの `PoleUpdCtl.invU₀` と `PoleParserRun.bInv₀` で、ルートの上で成り立つ）と `PoleJoin.Run.askedUNone`。

**5. `Run.bNoW`**（`PoleUpdRun.bNoW_of`。シグネチャは前と同じ）。触るフレームまでのフレームで、`pSt` のほかの添字かポインタを通すどの書き込みも `B` を書かない:

```
(∀ n < ix g, ∀ k, ResidU → AskedU → Asked → BcR(tr_n k)) ∧ keepA ∧ keepB ∧ coinBuf ∧ readC ∧ keep
  →  ∀ n < ix g, ∀ k, frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ pSt → NoW_B(tr_n k)
```

`InvS`、`InvU`、`BInv` で始まるフレームでは、主張 3 が更新ルーチンの書き込みで `InvU` を与えます。ほかのフレームでは、そこで `AskedU` が成り立ちます。

## 循環はない

| 定理 | 使う `PoleJoin.Run` のフィールド |
|---|---|
| `PoleErase.frames_eraseTo`、`Run.eraseNo`、`Run.askedAll` | `keep`（`cleanE`、`clean`、`noStore`）、`coinBuf`、`readC` |
| `PoleUpdRun.joint_frame` | `keep.cleanE`、`keepB`、`keepA`（と `hN`） |
| `PoleUpdRun.joint_frames`、`invU_run`、`askedU_none`。`Run.invUAll`、`Run.askedUNone` | `keep`、`keepB`、`keepA`、`coinBuf`、`readC`、`bufAll`（`InvS` のため）、そして `bKeep` は、最初のそのような書き込みより前の `InvS` のフレームの更新ルーチンの書き込みから離れたところでだけ（`Run.bKeep3`） |
| `Run.bNoW`（`PoleUpdRun.bNoW_of`） | `keep`、`keepB`、`keepA`、`coinBuf`、`readC`、`bKeep` |

どれも `Run.ctlR`、`Run.ctl6`、44 回目の `PoleUpd.invU_allA` を使いません。なので `Run.invUAll` は、`AskedU` が求める `bKeep` の部分を使いません。ルートの上では（操作の始めで `InvU` と `BInv`）、更新ルーチンの書き込みで `AskedU` は決して成り立たず、`bKeep` はそこで何も求めません。

## フィールド

* **加えた:** `keepA`: `∀ n < ix g, ∀ k, noCtl_n(k) → KeepA(tr_n k)`（44 回目の `invU_allA` の仮定 `PoleUpd.KeepA` を、各フレームのルーチン、モード、タスクの最初の書き込みより前で、走りに求める）。
* **狭めた:** `bKeep`: `∀ n < ix g, ∀ k, ResidU → AskedU → Asked → BcR(tr_n k)`（44 回目: `ResidU → Asked(early(n), …) → BcR`）。`Asked` はもうフレームが触るフレームより前であることを必要としません。`AskedU` は新しいものです。44 回目のフィールドより少なく求めます。
* **多く求める:** `coinBuf` と `readC`: `∀ n < ix g, ∀ k, noCtl_n(k) → …`（35 回目: `∀ n, n + 1 < ix g → ∀ k, …`）。触るフレームより前のフレームでは `noCtl_n(k)` はいつも成り立つ（`keep.noStore`）ので、そこでは同じことを求めます。触るフレームでは、最初のそのような書き込みまで求めます。35 回目のフィールドより弱くはありません。
* **除いた:** なし。
* `PoleNear.nCheck` には 5 つ目の部分 `PoleBcol.bcolCheck` があります（`nCheck_b`）。`Proof.PoleNear` はそれを `Proof.PoleBcol` から得ます。

シグネチャ: `route_1_1`、`Run.bNoW`、`Run.ctlR`、`Run.ctl6` は同じ。`Run.invUAll` は `hcB` も `hK` も取りません（それらは `hcN` とフィールド `keepA` にある）。また各フレームの始めでの `InvU` と `BInv` も与えます。`Run.eraseNo` は触るフレームまでのどのフレームも覆います（`n < ix g`、最初のそのような書き込みまで）。`Run.askedAll` は `hn : n < ix g` を取ります。`PoleErase.Asked` は `early` を取りません。

## 測ったこと

`pole-keep parser FM2 96`（動画。フレーム 900 から 1089 までのランダムな入力。最初の操作からのランダムな入力）:

| | 動画 | ランダム 900–1089 | 操作からのランダム |
|---|---|---|---|
| 各フレームのルーチン、モード、タスクの最初の書き込みまでの命令 | 3,116,556 | 52,722,654 | 92,839,687 |
| そのうちそのような書き込みをもつフレームのもの | 5,550 | 42,484 | 63,661 |
| そのうちコインのところの `BufV` が偽のもの（`coinBuf`） | 0 | 0 | 0 |
| そのうち `ReadC` が偽のもの（`readC`） | 0 | 0 | 0 |
| そのうち `ErACM` の書き込みのもの | 0 | 0 | 0 |
| 地上でのフレームの始め | 608 | 14,318 | 25,980 |
| そのうち `InvU` か `BInv` をもたないもの | 0 | 0 | 0 |
| `AskedU` が成り立つ更新ルーチンの書き込み | 0 | 0 | 0 |
| 新しい `bKeep` が求められる書き込み（`ResidU`、`AskedU`、`Asked`） | 0 | 0 | 0 |
| `keepA` の書き込み | 16,370 | 202,432 | 266,383 |
| そのうち保存されたバイトを書くもの | 0 | 0 | 0 |

なのでこれらの走りでは、触るフレームは最初のそのような書き込みまでコインのマップを保ち、ブロックのバッファの外でコインのタイルを読みません。どのフレームも `InvU` と `BInv` で始まり、新しい `bKeep` は一度も求められません。

## 46 回目のラウンド

`joint_frame` は、いま `InvU` の 1 歩を仮定として取ります（`joint_frameP`）。プレイヤーの番号 0（`PoleEnemy.InvC`）で始まるフレームでは、1 歩は `PoleEnemy` の歩きから来ます。それは、2 つの画面のバッファとつるの表への書き込みでだけの `KeepA` と、新しい 1 つの状態のフィールド `slots` を要ります。ほかのフレームでは、ここと同じく `PoleUpd` の歩きから来ます（`joint_frameC`、`joint_frameF`）。なので `keepA` は `PoleUpdRun.AskA` が成り立つところでだけ求められます。`PoleNear.nCheck` は 6 つ目の部分 `PoleEnemy.aCheck` をもち、`PoleEnemy` に移りました。[敵の書き込みはブロックのオブジェクトの保存されたバイトを書かない](f-6-17-30-PoleEnemy-ja.md) を見てください。

## 証明していないこと

* `keepA`（`PoleUpd.KeepA`）。このラウンドで測ったこと（探索はプログラムで、証明の部分ではない）:
  * `PoleKeepFar.farStore` は、アドレスが保存されたどのバイトよりも 255 より多く下にある書き込みをすでに片づけます。なので `KeepA` が求められるのは、アドレスが保存されたバイトに近い、コードの 88 か所だけです: 2 つの画面のバッファ、敵の表、つたの表で、RAM の同じページにあります。
  * それらの書き込みのそれぞれで `PoleNear.missT` を求める `PoleUpd` の歩き（`pole-keep saved probe2 none EX`、約 80 秒、4.2 GB）は、そのうち 18 か所で失敗します（ほかにパーサーの書き込みで失敗しますが、それは `PoleBcol` が片づけます）。それらを除く（`EX`）と、歩きは先へ進み、同じルーチンの次の書き込みで失敗します。前の走りが失敗したところも除いていく走りをさらに 12 回すると、失敗がなくなり、除いたところは 70 か所になります: 画面のバッファへの 54 の書き込み、つたの `NextVO`、敵の表への 15 の書き込み。歩きが片づけるのは 88 か所のうち 18 か所だけです（画面の更新自身のリセット、相対位置と画面外ビットのルーチン、タイトル画面、ゲームの終わり、ワープゾーンのルーチン）。場所で `keepA` を狭めても、そこから取り除けるのはこの 18 か所だけです。それはしていません。
  * 歩きが敵のスロット `X` を知らない理由（`pole-keep saved probe3`: 敵のループの中で表のキーに `X` と `ObjectOffset` をもたせ、ループの本体が `X` を知らずに戻るところを失敗とする `PoleUpd` の歩き。258,699 キー、145 秒、5.2 GB）: 本体は `X` と `ObjectOffset` を知って `EnemiesAndLoopsCore` から戻ります。そのあと `FloateyNumbersRoutine` が点を足します: `AddToScore` は歩きが知らない `CurrentPlayer` を読むので、`DigitsMathRoutine` の桁の添字 `Y` はわかりません。するとその書き込み `sta DisplayDigits,y` は RAM のミラーを通ってゼロページに届きうるので、歩きはそこで `ObjectOffset` を忘れ、`UpdateNumber` の `ldx ObjectOffset` はわからない `X` を与えます。呼び出し元にわたる合わせではありません。
  * 各フレームの始めで `CurrentPlayer` が 0 だと仮定すると（プローブだけの仮定で、コマンドラインで与える。227,241 キー、122 秒）、44 回目の敵の 8 か所のうち 6 か所が通ります: `CheckpointEnemyID`、`InitHammerBro`、`InitShortFirebar`、`InitDropPlatform`、`RunNormalEnemies`、`LargePlatformCollision`。`EraseEnemyObject` と `CMBits` はまだ失敗します: 大きな足場を描く別の道で、歩きは `ObjectOffset` も失います。またプローブは 1 つの道（タイマーのループ `DecTimersLoop` の書き込み）で `CurrentPlayer` そのものを失います。プローブのガードがそのバイトを守らないからです。
  * 画面のバッファ: 添字はバッファのオフセットで、それはフレームをまたいで生きます（フレームの始めの画面の更新は、描くバッファだけを空にする）。`NextVO`: 添字はつたのオフセットです。
  * もっと片づけるもの: `CurrentPlayer = 0` で始まり、それを守る `PoleUpd` の歩き。そのことは、触るフレームまでのどのフレームの始めでもすでに証明されています（`PoleTileKeep.frames_keepY`、フィールド `keepB` と `bufAll` から: `PoleTileKeep.watchB`、プレイヤーの番号は 0）。そして `keepB` は、添字やポインタを通すどの書き込みもそれを書かないことを求めます。次に、大きな足場の道での歩きの精度、2 つのバッファのオフセットのフレームをまたぐ上限。
* `ResidU` のほかのところでの `bKeep`: 触るフレームのルーチン、モード、タスクの最初の書き込みよりあとの `ErACM` の書き込み。つたの書き込みと `HandleEToBGCollision` の書き込み。`InvS` で始まらないフレームか、フレームの最初のそのような書き込みよりあとの、頭の 2 つの書き込みと更新ルーチンの書き込み。`InvU` と `BInv` の両方では始まらないフレームでの更新ルーチンの書き込み（ルートの上では、フィールドがあれば、そのようなフレームはない）。（48 回目のラウンドは `HandleEToBGCollision` の書き込みでの `bKeep` を狭めます: [敵の下の空のブロックはブロックのバッファの列をはずれる](f-6-17-31-PoleEToBG-ja.md)。）
* `coinBuf` と `readC`（いまは触るフレームの最初のそのような書き込みまでも）、`bufAll`、`keepB`、`stairRow`。

**ファイル.** `Theorems/PoleUpdRun.lean`（新しい）。`Theorems/PoleErase.lean`（`Asked`、`of_not_asked`、`key_pre`、`pc_pre`、`frame_erase_pre`、`frames_erase_pre`、`frames_eraseTo`）。`Theorems/PoleBcol.lean`（`key_preB`、`store_preB`、`frame_bcol_pre`、`frame_bcolF`）。`Theorems/PoleUpd.lean`（`bcolCheck` をもつ `PoleNear.nCheck`、`nCheck_b`、`nCheck_of`、`PoleUpd.notInv_of_residU`）。`Theorems/PoleJoin.lean`（`coinBuf`、`readC`、`bKeep`、`keepA`、`Run.bNoW`、`Run.eraseNo`、`Run.askedAll`、`Run.bKeep3`、`Run.invUAll`、`Run.askedUNone`、`Run.ctl6`）。`Main.lean`（`genPoleNear`、パーサーの 45 回目の数え、`pole-keep saved probe2`、`pole-keep saved probe3`）。
