[← Back](README-ja.md) | [English](f-6-17-28-PoleErase.md) | [Japanese](f-6-17-28-PoleErase-ja.md)

# 触るフレームより前のフレームはコインを消す書き込みに来ない

フィールド `bKeep` は、いくつかのポインタを通す書き込みで、その書き込みがブロックのバッファの列 `B` を書かないこと（`PoleBcol.BcR`）を求めます。その 1 つが `ErACM` の書き込みです: これは、最後のブロックのバッファのルーチンのポインタと行を通して、コインか斧をブロックのバッファから消します。43 回目のラウンドは、`B` と彼の高さを追って、この書き込みが `B` を外れることを示そうとして、失敗しました: 2 つ目のバッファより先の行になる高さでの横の確かめは `B` そのものを読み、歩きはそこで足りるだけのことを知りませんでした（[ブロックのオブジェクトの書き込み](f-6-17-26-PoleUpd-ja.md)）。

このラウンドは、触るフレームより前のフレームでは、この書き込みにまったく来ないことを示します。フィールド `bKeep` はそこではもう求めません。

## コードがすること

* `ErACM` が走るのは、プレイヤーの当たり判定のルーチンがコインのタイルを見つけたあと（頭、足、横で: `HandleCoinMetatile`）か、足が斧のタイルを見つけたあと（`HandleAxeMetatile`。そのまま `ErACM` に入る）です。
* 斧のコードは、先にモードをアドレスで書きます。触るフレームより前のフレームは、ルーチン、モード、タスクをアドレスで書きません（`FrameKeep.Frames.noStore`）。
* 1-1 の地上では、ブロックのバッファにコインのタイルはありません。

## 言葉

```
m           = フレームの始めの機械、i はその入力、tr(k) := trace(m, i, k) はその k 番目の命令
eSt         = ErACM の書き込み: その最初の STA (zp),Y                                    （PoleErase.eStOf）
ColMap(m)   = コインの地図: ブロックのバッファのどのバイトもコインのタイルを持たない   （PoleCoin.Coin.Q の PoleTileWalk.ColMap。PoleCoin と同じ）
early(n)    := n + 1 < ix g   （フレーム n は触るフレームより前）
Asked(early, m, i, k) := early → pc(tr k) = eSt → ¬ColMap(m)                             （PoleErase.Asked）
```

## 主張

`PoleErase.frame_erase`、`PoleErase.frames_erase`: `early(n)` のフレーム `n` がコインの地図で始まれば、それを保ち、その命令のどれも `ErACM` の書き込みではない:

```
early(n) ∧ ColMap(all n) ∧ (∀ k, BufAt(tr_n k) ∧ ReadC(tr_n k))
   →  ColMap(all (n + 1)) ∧ ∀ k, frame(tr_n k) = frame(all n) → pc(tr_n k) ≠ eSt
```

`FrameKeep` の歩き（どのフレームも操作中に始まる）、このファイルの歩き（`PoleErase.eCheck`）、フィールド `keep.cleanE` を使います（tr_n k := trace(all n, inp n, k)）。`BufAt` と `ReadC` はフィールド `coinBuf` と `readC` です（35 回目、[コインの地図](f-6-17-17-PoleCoin-ja.md)）。

`PoleErase.frames_eraseAll`: `ColMap(seq 0)` があれば、`early(n)` のどのフレーム `n` もコインの地図で始まり、その命令のどれも `ErACM` の書き込みではない。

`PoleJoin.Run.eraseNo`: ルートの地上の走りで同じこと。`ColMap(seq 0)` から（ルートでは定理 `PoleParserRun.coinMap₀`。エリアの切り替えの行から）。`PoleJoin.Run.askedAll`: これで、どのフレームのどの命令でも `Asked` が成り立つ（`early(n)` のところでは、フレームは地図で始まり、`eSt` に来ない）。

`PoleJoin.Run.bNoW`（シグネチャは同じ）: `Asked` が偽の命令（地図で始まる `early(n)` のフレームの、`eSt`）では、フレームは `eSt` に来ない（`frames_erase`）ので、示すことはありません。ほかのところは 43 回目と同じです。

## 証明

歩き（`PoleErase.walkE`）は、`PoleCoin` の歩き（`PoleCoin.walkC`、コインの地図をもつ操作中の 1 フレーム全体の歩き）を 2 つ変えたものです:

* ガードは `FrameKeep` のもの（`FrameKeep.guardK`）です。`PoleCoin` のガードは画面のバッファの制御バイトも守り、それは `Run.ctlR` から来ます。`Run.ctlR` は `Run.bNoW` を使うので、`Run.bNoW` がそれを使うと循環になります。`UpdScrollVar` での制御バイトのテスト（`ctlOK`）は外します。
* どの状態でも、テストは状態が `eSt` にないことを求めます。

`PoleCoin` と同じく: 当たり判定のルーチンでのプレイヤーの読み（`X` = 0）のすぐあとと、たたいたブロックの上の読みのすぐあとで、そこにコインのタイルがないとき（`PoleCoin.CoinRead`）、読んだバイトをコインのタイルでない片に分けます（`PoleCoin.pieceC`）。それは、どのステップも保つ地図（`BufAt`）と、`ReadC`（読んだコインのタイルはブロックのバッファの中にある）から来ます。なので、テストのコインの分かれ道には行きません。道はルーチン、モード、タスクをアドレスで書く命令で止まるので、斧の分かれ道は `ErACM` の前で止まります。ほかのステップは `FrameKeep` のものです。`live_stepE` は 1 ステップ、`frame_of_walkE` は命令についての帰納法で 1 フレーム、`frames_eraseAll` は `Frames.next` でのフレームについての帰納法です。

歩きの表は、`FrameKeep` のガードでの `PoleCoin` の探索（`PoleCoin.searchOfC`）から来ます（証明の一部ではない）。プライベートな証明 `Proof.PoleErase.pole_erase_walk : PoleErase.eCheck sy ctx = true`（native_decide）は、`PoleNear.nCheck` の 4 つ目の部分です（`PoleNear.nCheck_e`。`Proof.PoleNear` は `pole_near_su`、`pole_upd_walk`、`pole_erase_walk` から `nCheck` を証明する）。

循環はありません: `frames_erase` はフィールド `keep.cleanE`、`coinBuf`、`readC` とチェックを使い、`bKeep` も `Run.bNoW` も使いません。

## フィールド

狭めた（43 回目のフィールドより少なく求める）:

```
bKeep : ∀ n, n < ix g → ∀ k, ResidU(seq(a + n), inp(a + n), k) → Asked(early(n), seq(a + n), inp(a + n), k) → BcR(tr k)
        （43 回目: ResidU(…) → BcR(tr k)）
```

`Asked` は、フレームの始まりと命令の場所についての条件です。フィールドを足すこともなくすこともしません。ルートでは `Asked` はどこでも成り立つ（`Run.askedAll`）ので、フィールドは 43 回目のフィールドと同じ命令で求めます。ただし、触るフレームより前のフレームでは、`ErACM` の書き込みに来ることはありません。

シグネチャ: `route_1_1`、`Run.bNoW`、`Run.ctlR`、`Run.ctl6` は変わりません。`PoleNear.nCheck_of` は 3 つ目のチェック（`PoleErase.eCheck`）を取ります。

## 測ったこと

ROM で（ネイティブで）:

| チェック | 結果 | 時間、メモリ |
|---|---|---|
| 歩きの表（`pole-keep erase`: `FrameKeep` のガードでの `PoleCoin` の探索） | 5,314 状態、失敗 0。`ErACM` の書き込みにある状態 0。片をもつ読みのすぐあとの状態 21 | |
| `eCheck`（`pole-keep erase`） | true | 0.6 秒、0.1 GB |
| 全体の `prove.py` でのプライベートな `Proof.PoleErase` | できた | 1.6 秒 |
| プライベートな `Proof.PoleNear`（`sCheck ∧ uCheck`、それから `nCheck`） | できた | 147 秒 |

`pole-keep parser FM2 96`（exit 0）:

| | TAS | 900–1089 のランダム | 最初の操作からのランダム |
|---|---|---|---|
| 地上で操作中のフレームの始まり | 608 | 14,318 | 25,980 |
| そのうちコインの地図がないもの | 0 | 0 | 0 |
| 地上での `ErACM` の書き込み | 0 | 0 | 0 |
| 狭めた `bKeep` を求める書き込み（`ResidU` と `Asked`。どのフレームも触るフレームより前として数える） | 0 | 0 | 0 |

## 証明していないこと

* 触るフレームでの `ErACM` の書き込みでの `bKeep`: 歩きが使うフィールド `coinBuf` と `readC` は、それより前のフレームでだけ求められます。
* `ResidU` のほかの場所での `bKeep`: つるの書き込みと `HandleEToBGCollision` の書き込み。`InvS` で始まらないフレームでの、またはフレームのルーチン、モード、タスクをアドレスで書く最初の書き込みのあとの、頭の 2 つの書き込みと書き込むルーチンの書き込み。機械が `InvU` を持たないところの書き込むルーチンの書き込み（[保存された行と下位バイト](f-6-17-27-PoleSaved-ja.md) は `KeepA` から `InvU` を、`bKeep` を使う `Run.bNoW` を通してだけ得るので、この部分はなくならない）。

45 回目（[保存されたバイトとブロックのバッファの列を、いっしょに追う](f-6-17-29-PoleUpdRun-ja.md)）: `Asked(M,i,k) := noCtl≤(k) → pc(tr k) = eSt → ¬ColMap(M)`（`early` はない。`noCtl≤(k)`: `k` までにルーチン、モード、タスクをアドレスで書く書き込みがない）。前の部分についての補題 `key_pre`、`pc_pre`、`frame_erase_pre`、`frames_erase_pre`、`frames_eraseTo` は、触るフレームまでのどのフレームも、最初のそのような書き込みより前に `ErACM` の書き込みに来ないことを示します。`coinBuf` と `readC` は触るフレームでもその書き込みまで求めます。なので `bKeep` は、触るフレームでもそこまで、その書き込みで求めません。`Run.eraseNo` と `Run.askedAll` は触るフレームまでのどのフレームも覆います。

**ファイル。** `Theorems/PoleErase.lean`（新しい）。`Theorems/PoleUpd.lean`（`PoleNear.nCheck`、`nCheck_e`、`nCheck_of`）。`Theorems/PoleJoin.lean`（`bKeep`、`Run.bNoW`、`Run.eraseNo`、`Run.askedAll`）。`Main.lean`（`genPoleErase`、`genPoleNear`、`pole-keep erase`、解析の 44 回目の数）。
