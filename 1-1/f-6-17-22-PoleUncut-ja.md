[← Back](README-ja.md) | [English](f-6-17-22-PoleUncut.md) | [Japanese](f-6-17-22-PoleUncut-ja.md)

# 触るときのルーチンの書き込みのあとのブロックのバッファの列

36 回目のラウンド（[制御バイトとブロックのバッファの列に届きうる書き込み](f-6-17-19-PoleNear-ja.md)）は、フィールド `bKeep`（添え字やポインタを通す書き込みはブロックのバッファの列 `B` を書かない。触るフレームまでのフレーム）を、2 種類の場所で求めました:

* エリアの解析の列の書き込み以外の、ポインタを通す書き込み（`PoleNear.ResidB`）。
* 触るフレームで、ルーチン、モード、タスクを番地で書く最初の書き込みのあとの各命令。

このラウンドは、2 種類目の場所でこのフィールドを証明します。`bKeep` は `ResidB` でだけ求めます。

## 36 回目の歩きがそこで何も言わなかったわけ

フレームの歩きは、ルーチン、モード、タスクを番地で書くところで止まります（`FrameKeep` の切り方）。触るフレームより前のフレームには、そのような書き込みはありません（`keep.noStore`）。でも触るフレームには 1 つあります: 触ると旗のルーチンを書き、フレームの残り（オブジェクト、スクロール、エリアの解析）はそのあとに走ります。

## 歩き（`Theorems/PoleUncut.lean`）

36 回目の歩き（`PoleNear.searchN`、ガード `FrameKeep.guardE`、分け方 `SideLoop.spL`）に 2 つの変更をしたものです:

* 切らない: 歩きは、ルーチン、モード、タスクの書き込みのあとも、フレームの終わりまで続きます。
* テスト `okU` は `B` だけを求めます: 解析の書き込み以外の、添え字やポインタを通す各書き込みで、その書き込みが `B` を外す（`PoleNear.missT`）か、`ResidB` の場所であること。

ルーチンの書き込みのあと、フレームの残りはルーチンの新しい値で走るので、表は、そのような値ごとにフレームの残りの状態を持ちます。ROM では、探索に失敗はなく、表は 337,941 状態で、36 回目の 66,996 のおよそ 5 倍です（モードとタスクの書き込みでだけ切ると 337,756: 増えるのはルーチンの書き込みのためです）。探索は 62 秒、チェック `PoleUncut.uCheck`（探索を含む）はネイティブで 71 秒、2.3 GB です（`pole-keep uncut-check`）。

## 証明すること

`uncut_frame`: 操作中のフレーム `m` で、その命令が `guardE` の `CleanK` を満たすもの。各 `k` で:

```
frame(trace(m, k)) = frame(m)  ∧  pc(trace(m, k)) ≠ store  ∧  ¬ResidB(trace(m, k))  →  NoW(B, trace(m, k))
```

`k` より前のルーチン、モード、タスクの書き込みについての条件はありません。`uncut_frames`: 各フレーム `n < ix g` で同じこと。

`PoleJoin.Run.bNoW`（シグネチャは同じ）: `ResidB` では `bKeep` から、ほかは `uncut_frames` から。

## フィールド

狭めたもの（前より求めることが少ない）:

```
bKeep :  ∀ n, n < ix g → ∀ k,  ResidB(trace(all n, k))  →  BcR(trace(all n, k))
```

36 回目は `(ResidB(trace(all n, k)) ∨ ∃ j < k, CtlStore(trace(all n, j))) → BcR(trace(all n, k))` を求めました。フィールドは足していません。

`PoleNear.nCheck` は `PoleStair.sCheck && PoleUncut.uCheck` になり、ここで定義します。36 回目のチェック `PoleNear.nCheckN` はその一部ではありません。非公開の証明 `pole_near_walk : PoleNear.nCheck sy ctx = true` は `Theorems.PoleUncut` を読み込みます。42 回目（[頭がブロックのバッファに書くときはブロックのバッファの列を書かない](f-6-17-25-PoleHead-ja.md)）: `PoleNear.nCheck` はこの 2 つと `PoleHead.hCheck` で、`PoleHead` で定義します。`bKeep` は、`InvS` で始まるフレームで、ルーチン、モード、タスクの最初の書き込みより前の、頭の 2 つの書き込みでは求めません。43 回目（[ブロックのオブジェクトがブロックのバッファに書くときはブロックのバッファの列を書かない](f-6-17-26-PoleUpd-ja.md)）: `PoleNear.nCheck` はこの 2 つと `PoleUpd.dCheck` で、`PoleUpd` で定義します。

## 測ったこと

`pole-keep parser FM2 96`（地上で操作中に始まるフレーム）:

| | TAS | ランダム 900–1089 | 最初の操作からのランダム |
|---|---|---|---|
| ルーチン、モード、タスクの書き込みのあるフレーム（触るときのもの、ミスのときなどのもの） | 2 | 14 | 17 |
| フレームで最初のそのような書き込みのあとの命令 | 4,205 | 15,892 | 25,472 |
| そのうち `BcR` が偽のもの | 0 | 0 | 0 |

同じ探索で試したこと（証明の一部ではない。`pole-keep stair-try`）:

* [`PoleStair`](f-6-17-21-PoleStair-ja.md) の歩きに `B` のテストも足すと、`ResidB` の 5 つの書き込みでだけ失敗します（55 の失敗する状態）。37 回目に分かった通り、そこでは歩きは彼の高さを要ります。
* `PoleStair` の歩きに、書き込みがブロックのバッファにコインのタイルを残さないテスト（`PoleNear.missB`。フィールド `coinBuf` のため）を足すと、およそ 30 の書き込みで 978 の状態が失敗します: オブジェクトのコードで絶対アドレスに `X` か `Y` を足す書き込み（歩きは添え字も `A` も知らない）と、解析の書き込み（`A` は解析が描く列から来る）です。なので `coinBuf` は残ります。

## 証明していないこと

* `ResidB` の 5 つの書き込みでの `bKeep`。
* `coinBuf`、`readC`、`bufAll`、`keepB`、`tilesCol`: 変わらない。
* ビルドの時間: 非公開の `Proof.PoleNear`（両方のチェック）は、ほかの仕事が走る機械の上の `prove.py` 全体の中で 197 秒かかりました。37 回目は 55 秒でした。

**ファイル。** `Theorems/PoleUncut.lean`（新しい）。`Theorems/PoleJoin.lean`（`bKeep`、`Run.bNoW`）。`Main.lean`（`genPoleNear` は `Theorems.PoleUncut` を読み込む、`pole-keep uncut-check`、`pole-keep parser` の数）。
