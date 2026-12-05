[← Back](README-ja.md) | [English](f-6-17-30-PoleEnemy.md) | [Japanese](f-6-17-30-PoleEnemy-ja.md)

# 敵の書き込みはブロックのオブジェクトの保存されたバイトを書かない

フィールド `keepA`（45 回目のラウンド）は、触るまでのフレームの各命令で、各フレームのルーチン、モード、タスクをアドレスで書く最初の書き込みまで、絶対アドレスと添字を通す書き込みがブロックのオブジェクトの保存された行と下位バイトを書かないこと（`PoleUpd.KeepA`）を求めます。保存されたバイトに届きうるのは、コードの 88 のところだけです: 2 つの画面のバッファ、敵の表、つるの表。45 回目のラウンドは、`PoleUpd` の歩きが敵の表で添字を知らない理由を見つけました: スコアの数字はプレイヤーの番号で決まるところに書かれ、その歩きはプレイヤーの番号を知らないので、敵のスロットを忘れます。

ここでは、フレーム全体の 2 つ目の歩きが、敵の表への書き込みを片づけます。`keepA` は、プレイヤーの番号 0 で始まるフレームでは、2 つの画面のバッファとつるの表への書き込みでだけ求められます。そのために歩きは 1 つの状態の新しいフィールドを 1 つ必要とします: 敵のコードが RAM から敵のスロットを取る 4 つのところで、そのスロットは 6 より小さい（`slots`）。

また、`PoleUpd` の歩きは、いまつるの行をつるがそれを調べるところで分けます。なのでフィールド `bKeep` は、つるがブロックのバッファに書くところではもう求められません（主張 4）。

## 言葉

```
tr_n(k)      := trace(all n, inp n, k)              フレーム n の k 番目の命令
noCtl_n(k)   := ∀ j < k, CtlStore(tr_n j) = false   k より前にルーチン、モード、タスクをアドレスで書く書き込みがない
S            = 保存された 4 つのバイト: 保存された 2 つの行と 2 つの下位バイト          （PoleUpd.uI）
InvS(m)      = ブロックのオブジェクトのオフセットが 0 か 1                              （PoleOffset.InvS）
InvC(m)      = プレイヤーの番号が 0                                                     （PoleEnemy.InvC）
InvU(m)      = 保存されたどのバイトも許される値をもつ                                   （PoleUpd.InvU）
KeepA(x)     = x での、絶対アドレスと添字を通す書き込みで、farStore が片づけず、頭の 2 つの保存でないものは、S のバイトを書かない
                                                                                        （PoleUpd.KeepA）
resAt(x)     = x はそのような書き込みで、その基準が 2 つの画面のバッファ（1 つ目のバッファのオフセットのバイトの 8 バイト前から 128 バイト後まで）
               にあるか、つるのオブジェクトの表 VineObjOffset である                      （PoleEnemy.resAt）
KeepA2(x)    = resAt の書き込みでだけの KeepA(x)                                        （PoleEnemy.KeepA2）
AskA(M,i,k)  := InvS(M) → InvC(M) → resAt(tr k)                                         （PoleUpdRun.AskA）
SlotsOK(x)   = CheckBalPlatform の TAY で:              A < 6   （もう一方のつりあいのリフトのスロット）
               CopyFToR の最初の STA abs,Y で:          Y < 6   （クッパのもう半分のスロット）
               CopyFToR の最初のゼロページへの STX で:  X < 6   （同じスロット）
               KillVine の JSR で:                      X < 6   （つるのオブジェクトのスロット）  （PoleEnemy.SlotsOK）
```

## 歩き

`PoleEnemy` の歩き（`PoleEnemy.aCheck`）は、`PoleUpd` の歩きに 4 つのことを足したものです:

1. プレイヤーの番号は、フレームの始めで 0 と知られ（`InvC`）、ガードで守られます（`PoleEnemy.guardC`）。フィールド `keepB` は、添字かポインタを通す書き込みがそれを書かないことを言います（`PoleTileKeep.KeepB`）。なのでガードの `CleanK` が成り立ちます（`PoleEnemy.cleanK_C`）。ルートでは、触るフレームまでのどのフレームの始めでも `InvC` が成り立ちます（`PoleTileKeep.frames_keepY`、`keepB` と `bufAll` から）。
2. 敵のループ（`ProcELoop`: その命令か、その 2 つの戻り番地のどちらかがスタックにある）の中では、表の鍵は、状態が `X` と敵のスロット `ObjectOffset` について知っていることももちます（`PoleEnemy.keyA`）。なのでループの 6 回はまとめられません。
3. `SlotsOK` の 4 つのところで、スロットをもつレジスタを 6 より小さいその値に分けます（`PoleEnemy.spA`。分け方は `SlotsOK` を満たすどの機械もおおいます、`PoleEnemy.cov_spA`）。
4. 頭の 2 つの保存のほかの、添字かポインタを通す各書き込みで、歩きは `S` の各バイトについて `PoleNear.missT` を求めます。パーサーの列の書き込みと `resAt` の書き込みではのぞきます（`PoleEnemy.okA`）。

2 と 3 が要る理由（`pole-keep saved probe4` で測ったもの。証明の一部ではありません）:

* 1 と 4 だけでは、敵の表への書き込みはまだ失敗します: ループの各回がまとめられ、`ObjectOffset` は一部しか知られず、歩きでは全部は知られていないバイトを 1 増やすと知られないバイトになるので、スロットを失います。
* 1、2、4 では、コードが RAM からスロットを取る 3 つの道で失敗します: 2 つ組のつりあいのリフトの 2 つ目の落下（`PlatformFall` は、`X` = もう一方のスロット、`Enemy_State` から、でもう一方を動かします）、クッパのもう半分（`CopyFToR`、`DuplicateObj_Offset` から）、つるを消すところ（`KillVine`、`VineObjOffset` から）。`X` が知られないと、`ImposeGravity` の書き込み `sta SprObject_Y_Position,x`（ゼロページと `X`）は `ObjectOffset` に届きえます。`EraseEnemyObject` の `sta Enemy_Flag,x` も同じです。
* 4 つすべてでは: 失敗なし。315,278 個の鍵、失敗 0、探索はおよそ 116 秒、チェックは 132 秒、5.53 GB（`pole-keep enemy check`）。

## 主張

**1. 1 つのフレーム**（`PoleEnemy.inv_frameA`）。チェック `aCheck`、フィールド `keep.cleanE`、フレームの命令での `KeepB` があれば:

```
StartK(m) ∧ InvS(m) ∧ InvC(m) ∧ InvU(m) →
  ∀ d, (∀ j < d, ¬CtlStore(tr j)) → (∀ j < d, KeepV2(tr j)) → (∀ j < d, SlotsOK(tr j)) → InvU(tr d)
```

`KeepV2(x)` は、`KeepA2(x)` と、パーサーの列の書き込みでは `S` のバイトへの書き込みがないこと、です（`PoleEnemy.keepV2_of_A2`）。`okA` が成り立つ状態からの 1 歩は `InvU` を保ちます（`PoleEnemy.okA_spec`）。帰納法は `PoleEnemy.inv_prefixH` です（`SlotsOK` を要る分け方のための、歩きの帰納法）。

**2. 1 つのフレーム、`InvU` とブロックのバッファの列をいっしょに**（`PoleUpdRun.joint_frameP`、`joint_frame`、`joint_frameC`、`joint_frameF`）。45 回目のラウンドの `joint_frame` は、いま `InvU` の 1 歩を仮定として取ります（`joint_frameP`）。`InvS`、`InvU`、`BInv` で始まるフレームでは:

* `InvC` で始まるなら、1 歩は主張 1 から来ます。フレームの最初のそのような書き込みより前の `KeepA2` と `SlotsOK` を使います（`joint_frameC`）。
* そうでないなら、そこでの `KeepA` をもつ `PoleUpd` の歩きから来ます（`joint_frame`、45 回目と同じ）。

`joint_frameF` は、`AskA` が成り立つところでの `KeepA` と `SlotsOK` を取ります: `InvC` のフレームでは、`resAt` のどの書き込みでも `AskA` が成り立ちます（`PoleUpdRun.keepA2_of_ask`）。`InvC` でないフレームでは、`AskA` はどこでも成り立ちます（`PoleUpdRun.askA_of_not`）。

**3. フレームたち**（`PoleUpdRun.joint_frames`、`invU_run`、`askedU_none`、`bNoW_of`）。45 回目と同じで、新しい形のフィールド `keepA` と新しいフィールド `slots` を使います:

```
keepA : ∀ n < ix g, ∀ k, noCtl_n(k) → AskA(all n, inp n, k) → KeepA(tr_n k)
slots : ∀ n < ix g, ∀ k, noCtl_n(k) → SlotsOK(tr_n k)
```

`PoleJoin.Run.bNoW`、`Run.invUAll`、`Run.askedUNone` はこれらを走りから取ります。それらの形は変わりません。`PoleNear.nCheck` は 6 つ目の部分 `PoleEnemy.aCheck` をもちます（`nCheck_a`。`nCheck` とその部分は `PoleUpd` から `PoleEnemy` に移りました）。`Proof.PoleNear` はそれを新しい非公開の証明 `Proof.PoleEnemy` から取ります。

**4. つるの書き込みとブロックのバッファの列**（`PoleUpd.spU`、`PoleUpd.residU`、`PoleUpd.ResidU`、`PoleUpd.of_not_residU`、`PoleUpdRun.bNoW_at`）。フィールド `bKeep` は、歩きが残すポインタを通す書き込み（`PoleUpd.ResidU`）で、その書き込みがブロックのバッファの列 `B` を書かないことを求めます。その 1 つは、つるがのぼるタイルをブロックのバッファに書き込むところです（`KillVine` のコードから、`WrCMTile`）。その行 `Y` はブロックのバッファの手続きから来て、下位 4 ビットは 0 と知られ、上位 4 ビットは知られません。つるは `Y` がブロックのバッファの行の中にあるかを調べ（`CPY #`）、そうでなければ去りますが、歩きの比較は `Y` をせばめません。いま `PoleUpd` の歩きは、その調べで `Y` をその値に分けます（知られないビットが 4 つ以下のとき。分け方はどの機械もおおいます）。すると調べが分かれ道を決め、書き込みの行き先は `B` をはずれます（`PoleNear.missT`）。なので `ResidU` は、`InvS` で始まるフレームの、そのフレームの最初のそのような書き込みより前の、つるの書き込みをのぞき、`bKeep` はそこでは求められません。このためにフィールドは足しません。

`HandleEToBGCollision` の書き込みは残ります: 歩きではその行がブロックのバッファの行の外でありえます（`pole-keep saved probe4` で測った: そこでも `Y` を分けると、歩きはそのような 3 つの行でまだ失敗する）。その書き込みの前にそれを抑える調べがないからです。書き込みは、そこで読んだバイトがある決まった空白のタイルのときだけ起こり、`B` はその値をもちません（`PoleBcol.BInv`）が、歩きはそこで読むバイトを知りません。（48 回目のラウンドはこの書き込みでの `bKeep` を狭めます: ポインタの下位バイトのビット 7 を歩きのキーに持つと、`B` の行でだけ失敗します。[敵の下の空のブロックはブロックのバッファの列をはずれる](f-6-17-31-PoleEToBG-ja.md)。）

## 循環がない

| 定理 | それが使う `PoleJoin.Run` のフィールド |
|---|---|
| `PoleEnemy.inv_frameA` | `keep.cleanE`、`keepB`（と仮定としての `KeepV2`、`SlotsOK`） |
| `PoleUpdRun.joint_frameC`、`joint_frameF` | `keep.cleanE`、`keepB`、`keepA`、`slots`（と `hN`） |
| `PoleUpdRun.joint_frames`、`invU_run`、`askedU_none`、`Run.invUAll`、`Run.askedUNone` | 45 回目と同じものと `slots` |
| `Run.bNoW`（`PoleUpdRun.bNoW_of`） | 45 回目と同じものと `slots` |

ここでは `InvC` を走りの事実として使いません: どの定理もフレームの始めでそれによって場合を分けます。

## フィールド

* **狭めた:** `keepA`: `AskA` が成り立つところでだけ求めます（45 回目: フレームの最初のそのような書き込みより前のどの命令でも）。ルートでは、どのフレームも `InvS` と `InvC` で始まります（`PoleOffset.invS_frames`、`PoleTileKeep.frames_keepY`）。なので `keepA` はそこでは `resAt` の書き込みでだけ求められます: 2 つの画面のバッファへの 69 の書き込みと、つるの書き込み `NextVO`（コードの 70 のところ。45 回目: 近いところ 88、そのうち `PoleUpd` の歩きが 18 を片づけた）。45 回目のフィールドより求めることが少ない。
* **狭めた:** `bKeep`: `InvS` で始まるフレームの、そのフレームの最初のそのような書き込みより前の、つるの書き込みでは求めません（その前提 `PoleUpd.ResidU` がせまい）。45 回目のフィールドより求めることが少ない。
* **足した:** `slots`（`SlotsOK`、1 つの状態、4 つのところ）。
* いっしょにすると、45 回目のフィールドより弱くはありません: 4 つのスロットのどれかが 6 以上である走りでは、`keepA` が成り立っていても `slots` は成り立ちません。
* **取り除いた:** なし。

足した記号: `CheckBalPlatform`、`CopyFToR`、`KillVine`、`VRAM_Buffer1_Offset`、`VineObjOffset`。

## 測ったもの

`pole-keep parser FM2 96`（動画。フレーム 900 から 1089 までのでたらめな入力。最初の操作からのでたらめな入力）:

| | 動画 | でたらめ 900–1089 | 操作からでたらめ |
|---|---|---|---|
| 地上のフレームの始め | 608 | 14,318 | 25,980 |
| そのうちプレイヤーの番号が 0 でない（`InvC` が偽） | 0 | 0 | 0 |
| 46 回目の `keepA` を求める書き込み（`AskA`） | 8,316 | 88,587 | 117,503 |
| そのうち `resAt` の書き込み | 8,316 | 88,587 | 117,503 |
| そのうち保存されたバイトを書くもの | 0 | 0 | 0 |
| （45 回目: `keepA` の書き込み） | 16,370 | 202,432 | 266,383 |
| `SlotsOK` の 4 つのところに来た回数 | 0 | 0 | 0 |
| `SlotsOK` が偽の命令 | 0 | 0 | 0 |
| つるのブロックのバッファへの書き込み | 0 | 0 | 0 |
| 46 回目の `bKeep` を求める書き込み | 0 | 0 | 0 |
| 地上のフレームの始めでの 1 つ目の画面のバッファのオフセット: いちばん大きい値 | 37 | 37 | 37 |
| 画面のバッファの制御のバイトが 6 の地上のフレームの始め | 196 | 1,384 | 995 |
| `resAt` の書き込みでのいちばん大きい添字 | 64 | 64 | 64 |
| 地上のフレームの始めでの 2 つ目の画面のバッファのオフセット: いちばん大きい値 | 29 | 29 | 29 |
| それが 0 でなく制御のバイトが 6 でない地上のフレームの始め | 0 | 0 | 0 |

なのでこれらの走りでは、どのフレームもプレイヤーの番号 0 で始まり、`keepA` は画面のバッファの書き込みでだけ求められ（つるの書き込み `NextVO` には来ない）、どの書き込みも保存されたバイトを書かず、`SlotsOK` の 4 つのところには来ず、どのフレームの始めでも「制御のバイトが 6 か、2 つ目のバッファのオフセットが 0」が成り立ちます。

## 証明していないこと

* `resAt` の書き込みでの `keepA`:
  * 画面のバッファ。添字はバッファのオフセットで、フレームをまたいで生きるバイトです。歩きの計算は、一部しか知らないバイトを忘れます: そのようなバイトを 1 増やすか足すと、知られないバイトになります（`TaintRun.aincV`、`TaintRun.aadc`）。なので歩きは、各書き込みでオフセットのちょうどの値を要ります。
  * 2 つ目のバッファ（69 のうち 11 の書き込み）: フレームの始めの画面の更新は、画面のバッファの制御のバイトが 6 のとき、そのオフセットを 0 にします。6 でないとき、オフセットはすでに 0 です（それを上げるのはエリアのパーサーの 2 つの描く手続きだけで、それらは制御のバイトを 6 にして終わります）。なので各フレームの始めで「制御のバイトが 6 か、オフセットが 0」が成り立つはずです（測った走りでは、どのフレームの始めでも成り立つ: 上）。これは 2 つのバイトの「または」です。フレームの歩きは、1 つのバイトの知られたビットだけを運びます（`FrameKeep.Watched`）。なのでここでは証明しません。
  * 1 つ目のバッファ（58 の書き込み）: そのオフセットは、制御のバイトが 6 でないときにだけフレームの始めで 0 になります。パーサーのタスクは 8 の周期でまわります（`AreaParserTaskHandler`）: その中心、2 回描く、列を 1 つ進める、その中心、2 回描く、属性の表といっしょに列を 1 つ進める。なので 3 つまで続けてフレームが制御のバイト 6 で終わり、オフセットはそのあいだ足されていきます（コードから読んだもの。測ったもの: 上の走りでは、フレームの始めでオフセットは 37 以下）。1 つのフレームの中でも、歩きはオフセットのちがう道をまとめます（スコアをもう 1 回書くと 9 バイト足される。コードから読んだもの）。なので後の書き込みでオフセットはちょうどには知られません。上限には両方が要ります: フレームをまたぐパーサーの周期と、表の鍵の中のオフセット（鍵が増える: 歩きはすでに 5.53 GB です）。
  * つるの書き込み `NextVO`: 添字はつるの数 `VineFlagOffset` で、フレームをまたいで生きるバイトです。
* `slots`（`SlotsOK`）。4 つのスロットは、フレームをまたいで生きるバイトです（つりあいのリフトの `Enemy_State`、`DuplicateObj_Offset`、`VineObjOffset`）。測った走りでは 4 つのところのどれにも来ません（上）。
* `HandleEToBGCollision` の書き込み、`InvS` で始まらないフレームかそのフレームの最初のそのような書き込みのあとのつるの書き込みでの `bKeep`、と 45 回目のリストの残り。`coinBuf`、`readC`、`bufAll`、`keepB`、`stairRow`。

**ファイル。** `Theorems/PoleEnemy.lean`（新しい。`PoleUpd.lean` から移した `PoleNear.nCheck` とその部分も）。`Theorems/PoleUpdRun.lean`（`AskA`、`askA_of_not`、`keepA2_of_ask`、`joint_frameP`、`joint_frameC`、`joint_frameF`。`joint_frameP` を通す `joint_frame`。`AskA` と `slots` をもつ `joint_frames`、`invU_run`、`askedU_none`、`bNoW_of`）。`Theorems/PoleUpd.lean`（`nCheck` を移した。`UP.vCp`、`UP.vSt`、`spU` のつるの調べでの分け方、`residU`、`ResidU`、`of_not_residU`、`notInv_of_residU`、`dCheck`、`dCheck_v`）。`Theorems/PoleUpdRun.lean` は `bNoW_at` も。`Theorems/PoleJoin.lean`（`keepA`、新しい `slots`、`Run.bNoW`、`Run.invUAll`）。`Smbrta/Syms.lean`、`tools/smb-symbols.txt`（5 つの記号）。`Main.lean`（`genPoleEnemy`、`genPoleNear`、`pole-keep enemy check|places`、`pole-keep saved probe4`、パーサーの 46 回目の数え）。
