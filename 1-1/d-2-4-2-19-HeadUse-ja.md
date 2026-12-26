[← Back](README-ja.md) | [English](d-2-4-2-19-HeadUse.md) | [Japanese](d-2-4-2-19-HeadUse-ja.md)

# 頭のための読み: コードがバイトを使うとき

**主張（証明した）.** 部屋のフレームの 2 つの歩きは、頭の条件なしで成り立つ。ただしどの命令も頭のチェックの固いタイルのテスト（`solidAt`）にないこと。
部屋のフレームのどの命令も、頭のオフセットのない `SiteOK` を満たす必要がある: 頭のための読みは、どの読みとも同じく、リストのタイルを返す。

1. パート d の部屋の歩き（`ScreenPage.roomCheck` の歩き）: 横の土管に入る前のどのフレームも部屋の条件で始まり、入るときタイマーは長いもので、ページとロックは
   基準のもの（`room_runC`）。
2. パート c の部屋の地図の歩き（`RoomMap.mapCheck` の歩き）: 最初のコントロールから入るまでのどのフレームも地図つきの部屋の条件で始まり、どの命令も `Clean` で、
   どの命令も頭の当たりのルーチン（`PipeWrites.headAt`）にもぶつかり（`SideFrame.bumpAt`）にもない（`rows_C`）。

その検査（`roomCheckC`、`mapCheckC`）は private のファイル `Proof/HeadUse.lean` で `native_decide` で証明する。

**主張（測っただけで、証明していない）.** 小さいプレイヤーの部屋のどのフレームでも、プレイヤーの当たりのルーチンは `solidAt` に来ない（`SolidNo`）。読みで
言うと: ブロックのバッファのルーチンが頭のために空のタイルでもコインでもないバイトを読むとき、縦の速さは 0 以上か、高さの 16 px のマスの中の位置が 4 px より下
（`HeadUse`）。そのときコードはそのバイトを使わない: 足のチェックに進む。

フィールドは変えていない。足したフィールドはない。ルートはまだこのファイルを使わない: 部屋のフレームのほかの歩きは、まだ頭の条件つきの `SiteOK` を求める
（「証明していないこと」を見よ）。

`read` はブロックのバッファのルーチンの `LDA (zp),Y`、`val(m)` はそれが読むバイト、`save` はルーチンのオフセットのバイト、`heads` は頭のオフセット、`H` は頭の
タイル（`P.headTiles`: 空のタイルとコイン）。`vy(m)` はプレイヤーの縦の速さ（符号つきのバイト）、`y(m)` は高さ、`lo` はコードが高さの下 4 ビットをテストする境
（ROM から読む、`lowOf`: 4 px）。`solidAt` は頭のチェックが固いタイルのテストを呼ぶところ（`HeadUse.solidAt`、シンボル `PlayerBGCollision` と `DoFootCheck`
から見つける）。`P` は部屋の場所（`placesR`）、`r` は基準の機械。`tr_n(j)` はフレーム `n` の `j` 命令のあとの機械、`seq n` はフレーム `n` の始めの機械。

## 命題

```
HeadUse(m)  :=  pc(m) = read  →  m(save) ∈ heads  →  val(m) ∈ H  ∨  vy(m) ≥ 0  ∨  y(m) mod 16 < lo
SolidNo(m)  :=  pc(m) ≠ solidAt
noHeads(P)  :=  頭のオフセットのない P（heads = []）

of_readH          :  ReadH(m)  →  HeadUse(m)
of_free           :  headSub,  TilesIn(m),  ZeroIn(m),  ReadIn(m),  HeadFree(m)  →  HeadUse(m)
useB_spec         :  useB(m) = true  →  HeadUse(m)                      （測るプログラムが走らせる検査）
tilesFor_noHeads  :  tilesFor(noHeads(P), A) = P.tiles                  （歩きのステップは読みでリストのすべてのタイルを返す）
siteOK_iff        :  SiteOK(P, m)  ↔  SiteOK(noHeads(P), m) ∧ ReadH(m)
siteOK_noHeads    :  SiteOK(P, m)  →  SiteOK(noHeads(P), m)              （古い仮定から新しい仮定が出る）

frame_of_walkC :  walkC(stops) が S から成功,  S が m を覆う,  ∀ j, SiteOK(tr(j)) ∧ pc(tr(j)) ∉ stops
                  →  フレームは歩きが受け入れる状態で終わる          （walkC: 道を stops で終える ScreenPage.walkS）

room_runC :  roomCheckC = true,  Room(seq c),  c ≤ e,
             ∀ n ∈ [c, e), ∀ j,  SiteOK(noHeads(P), tr_n(j))  ∧  SolidNo(tr_n(j)),
             ∀ n ∈ [c, e),  rt(seq n) = rt(r),   rt(seq e) = eng
             →  (∀ n ∈ [c, e), Room(seq n))  ∧  timer(seq e) = long  ∧  page(seq e) = page(r)  ∧  lock(seq e) = lock(r)

rows_C    :  mapCheckC = true,  seq b は変化の行にありコントロールがある,
             ∀ n ∈ [b, a), ∀ j,  SiteOK(noHeads(P), tr_n(j))  ∧  SolidNo(tr_n(j)),   ∀ n ∈ [b, a),  rt(seq n) = rt(r)
             →  ∀ n ∈ [b, a):  RoomCond_map(seq n)  ∧  ∀ j,  Clean(tr_n(j))  ∧  pc(tr_n(j)) ≠ headAt  ∧  pc(tr_n(j)) ≠ bumpAt
```

`Room` は `ScreenPage` の部屋の条件、`RoomCond_map` は `RoomMap` のもの（ブロックのバッファの地図のビットつき）。`rt`、`timer`、`page`、`lock` はルーチンの
バイト、長いタイマー、画面のページ、スクロールのロック。`eng` は横の土管のルーチン。`room_runC` と `rows_C` で、古い定理（`ScreenPage.room_run`、
`RoomMap.cond_of_rows`、`clean_of_rows`、`head_of_rows`、`bump_of_rows`）は、かわりに頭の条件つきの `SiteOK(P, tr_n(j))` を求める。

`ReadH`、`HeadFree`、`ZeroIn`、`ReadIn`、`TilesIn`、`headSub` は [頭の読みを地図の頭のマスから](d-2-4-2-10-HeadFree-ja.md) のもの。
`SolidNo` が置きかえるフィールドは

```
roomRead  :  ∀ n ∈ [b₁, a₂),  ∀ j,  HeadFree(tr_n(j))                  （今。ラウンド 48 の走り 1 で偽）
roomSolid :  ∀ n ∈ [b₁, a₂),  ∀ j,  SolidNo(tr_n(j))                   （案。測った小さいプレイヤーのどの走りでも真）
```

## 頭のための読みのあとのコード

プレイヤーの当たりのルーチンは、高さが上の端より上でないときだけ、頭のためにブロックのバッファのルーチンを呼ぶ。ブロックのバッファのルーチンはマスを読み、
そのバイトをゼロページの一時のバイトに置き、高さの下 4 ビットを別の一時のバイトに置き、バイトを返す。そのあと頭のチェック:

1. バイトが空のタイル: 足のチェックへ;
2. バイトがコイン: コインをとる;
3. 縦の速さが 0 以上: 足のチェックへ;
4. 高さの下 4 ビットが `lo` より小さい: 足のチェックへ;
5. それ以外は固いタイルのテストを呼ぶ（`solidAt`）。固いタイルならぶつかる: ぶつかる音と縦の速さ 1（`SideFrame.bumpAt`）。
   ほかのタイルなら頭の当たりのルーチン（`PipeWrites.headAt`）へ。これはブロックを突くかレンガを壊し、ブロックのバッファを変える。

だからバイトを使うのは 5 だけ。3 と 4 ではルーチンは 1 と同じように進み、ちがいは 3 つ: アキュムレータと `Y`（どちらも足のチェックで読みなおす）、タイルを持つ
一時のバイト（足のチェックの読みがまた書く。足のチェックはかならず来る: 頭のチェックと足のチェックは高さに同じ境を求める）、時間（数十サイクル）。コインのテスト
の呼び出しが書くスタックのバイトは、足のチェックの呼び出しがまた書く。

読みでの `HeadUse` とすべての命令での `SolidNo` は、上のコードによって、実際の機械では同じことを言う（測った: 下で両方を数える。ここでは証明していない）。

## 測ったもの

Lean の機械での `buffer-ctl-check RUN N headuse`: 与えた走りの部屋のフレームと、そこからの自分の走り（フレームごとのランダムな入力の走りを `N` 本、押しつづける
入力の走りを `N` 本）、そのまま（小さい）とポークで大きくしたもの、命令ごとに、命令での大きさで分けて数える。小さいプレイヤーの読みが `HeadUse` を満たさないか、
小さいプレイヤーが `solidAt`、`bumpAt`、`headAt` に来るか、与えた走り自身のフレームがそのどれかをすれば、終了コード 1。

| 走り、`N` | プレイヤー | 走りの数 | フレーム | 頭の読み（大、小） | `HeadUse` 偽 | `solidAt` で | `bumpAt` で | `headAt` で | `HeadFree` 偽 | `ReadH` 偽 | 終了コード |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ラウンド 48 の走り 1、0 | 小さい（そのまま） | 1 | 60 | 0、60 | 0、0 | 0、0 | 0、0 | 0、0 | 0、2 | 0、2 | 0 |
| ラウンド 48 の走り 1、0 | 大きくした | 1 | 60 | 60、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0 |
| ラウンド 48 の走り 2、0 | 大きい（そのまま） | 1 | 134 | 134、0 | 1、0 | 1、0 | 0、0 | 1、0 | 10、0 | 3、0 | 1 |
| 動画、100 | 小さい（そのまま） | 201 | 75,446 | 0、75,446 | 0、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0 |
| 動画、100 | 大きくした | 201 | 74,587 | 74,587、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0、0 | 0 |

どの組も、命令での大きさで分けた（大、小）。走り 1 で `HeadFree` が偽の 2 つの読みは、ラウンド 48 の落ちているときのもの: そこで `HeadUse` は成り立つ
（縦の速さは 2 と 3）。`ZeroIn` のないフレームの始めは、走り 2 の 1 つ（下）のほかにない。

このリポジトリの外の測るプログラム（始めの状態は動画の部屋のフレーム。大きいのはポーク。機械が読むバイトで数える）:

| 探索 | プレイヤー | フレーム | 頭の読み | `HeadUse` 偽 | `HeadFree` 偽 |
|---|---|---|---|---|---|
| ランダムな走り 5,000 本（半分はフレームごとの入力、半分は 1 から 24 フレーム押しつづける入力。どれも 600 フレームまで） | 小さい | 2,027,726 | 2,027,726 | 0 | 0 |
| 同じもの | 大きい | 1,992,524 | 1,992,524 | 0 | 21 |
| 11 の入力からの 8 フレームのすべての入力の列、ブロックの近くの 30 の状態から、状態をまとめて | 小さい | 3,170,838 | 3,170,838 | 0 | 0 |
| 同じもの、縦の土管の近くの 30 の状態から | 小さい | 2,101,187 | 2,101,187 | 0 | 0 |

`HeadFree` が偽の大きいプレイヤーの 21 の読みは、しゃがんでブロックの一番上の行の中にいるとき（y 144 で x 63 から 72、縦の速さ 0）: そこでコードは足のチェック
に進む。小さいプレイヤーの頭のための読みでの一番小さい高さは 45 px。

## 走り 2: 大きいプレイヤーがレンガを壊す

ラウンド 48 の走り 2（キノコをとる実際の走り）では、大きいプレイヤーの、部屋のフレーム 106（部屋で最初に操作できるフレームから数える）で、頭のための読みがブロックの左上のレンガを返す。
縦の速さは −4、高さの下 4 ビットは 12。ルーチンは `solidAt` と `headAt` に来て、レンガが壊れる。そこで `HeadUse` は偽。
`buffer-ctl-check RUN2 0 headuse`（終了コード 1）はこの読みだけを見つける: `HeadUse` が偽の読みが 1 つ（x 56、y 156、縦の速さ −4）、`solidAt` の命令が
1 つ、`headAt` の命令が 1 つ、`bumpAt` の命令はなし、`ZeroIn` のないフレームの始めが 1 つ（走り自身のフレームで 4 つの失敗）。

走り 2 で偽なもの（どれもその部屋のフレームで偽。どれも `SiteOK` のもとで証明していて、その頭の条件がそこで偽）:

* フィールド `roomRead`（`HeadFree`）と `SiteOK` の頭の条件（`ReadH`）、だから `Run.roomSites` の結論;
* 歩きの不変条件 `ZeroIn`（壊れたマスは機械では空、地図ではレンガ）、1 つのフレームの始めで;
* パート c の `RoomMap.head_of_rows`（`headAt` の命令はない）と地図つきの部屋の条件（`RoomMap.cond_of_rows`）: `room-map-check RUN2 0` は 134 フレームのうち
  27 が条件の外、1 つのフレームの始めで地図の外のビットを見つける;
* 壊れたあとで `Run.roomBlocks` と `Run.roomCollisionMap` が言うこと（ブロックのバッファはコインのほかは地図のバイト）。

分ける条件: **部屋のフレームのどの命令も `solidAt` にない**（`SolidNo`）。測った小さいプレイヤーのどの走りでも真で、走り 2 で偽。大きいプレイヤーの場はパワーアップ
のある走り（1-1-0-6-2）。そこでは、レンガを壊すか固いタイルにぶつかると `SolidNo` は偽。

## 切る歩き

`walkC stops` は `ScreenPage.walkS` に場合を 1 つ足したもの: 命令が `stops` にある状態はその道を終え、それ以上なにも確かめない。`walkTC` はパート c の
`RoomMap.walkT` に同じことをする。その証明（`frame_of_walkC`、`frame_of_walkTC`）は古い歩きのものに仮定を 1 つ足したもの: フレームのどの命令も `stops` に
ない。止まるところの状態は同じ命令の機械を覆い、仮定はそういう機械がないと言う。表を作る探索（`searchSC`、`searchTC`）も止まるところで道を終える。

場所 `noHeads(P)` では、頭のための読みのステップはリストのすべてのタイルを返す（`tilesFor_noHeads`）。だから歩きは頭のチェックに進む。切らないと失敗し、
`solidAt` で切ると閉じる（`buffer-ctl-check MOVIE 0 headwalk`、終了コード 0。検査の前に走らせる表の探索）:

| 歩き | ステップ | 失敗 | キー | フレームの終わり | `solidAt` のキー | `headAt` か `bumpAt` の状態 |
|---|---|---|---|---|---|---|
| `ScreenPage`、そのまま | 207,973 | 0 | 35,773 | 20 | 0 | |
| `ScreenPage`、頭のオフセットなし、切る | 208,809 | 0 | 35,913 | 20 | 20 | |
| `ScreenPage`、頭のオフセットなし、切らない | 210,893 | 4 | 36,045 | 20 | | |
| `RoomMap`、そのまま | 209,594 | 0 | 36,163 | 20 | 0 | 0 |
| `RoomMap`、頭のオフセットなし、切る | 210,970 | 0 | 36,443 | 20 | 40 | 0 |
| `RoomMap`、頭のオフセットなし、切らない | 213,474 | 56 | 36,707 | 20 | | 8 |

パート d のほかの歩きでも同じこと（探索だけ。検査も証明もない）:

| 歩き | そのまま: 失敗、アイドルループ以外での一番遅い最後のドット | 頭のオフセットなし、切る: 失敗、一番遅い最後のドット、`solidAt` のキー |
|---|---|---|
| `RoomLate.recCheckT` の (ii) | 0、55,128 | 0、55,236、20 |
| `RoomLate.recCheckT` の (iii) | 0、55,128 | 0、55,236、100 |
| 時間つきの (i)（`N` = 3 の `headtime`） | 0、83,342 | 0、83,342、20 |
| 時間つきの (iv)（`N` = 3 の `headtime`） | 0、83,342 | 0、83,342、20 |
| `HeadSide` の `Xbit` の歩き | 0（5,933,508 ステップ） | 48（6,953,226 ステップ）、`solidAt` のキー 1,392 |
| `HeadSide` の `Xbit` の歩き、頭のための読みは地図のバイトが `SideEntryRule.spots` の横の土管の 2 つのタイルのマスにない | | 12（6,445,653 ステップ）、`solidAt` のキー 768 |

境 `L` は 83,342 ドット（`buffer-ctl-check MOVIE 0 headtime` と `… 3 headtime`、終了コード 0）。だから時間の歩きも切って閉じるが、`HeadSide` の歩きは閉じない:
それは `HeadFree` で頭を横の土管のマスから外に保ち、`SolidNo` はそれをしない。頭を横の土管の 2 つのタイルのマスの外に保つだけでも足りない。測ったどの走り
（走り 1 と 2、`N` = 100 の動画、小さいものと大きくしたもの）でも、地図でこの 2 つのタイルのどちらかのマスにある頭のための読みはない。

## 証明していないこと

* `HeadUse` と `SolidNo` は測っただけ。読みでの `HeadUse` からあとの命令での `SolidNo` が出ること（上のコード）も証明していない。
* フィールド `roomRead` は残り、走り 1（小さいプレイヤー）で偽。ルートがそれを外せるのは、部屋のフレームのすべての歩きが頭のオフセットのない `SiteOK` と
  `SolidNo` を求めるようになってから:
  * `Run.roomSites` は部屋のすべての命令で頭の条件つきの `SiteOK` を結論する。その結論は走り 1 で偽。だからそれを与えるフィールドの集まりは、走り 1 で真に
    なれない。かわりに `SiteOK(noHeads(P), ·)` を、フィールド `roomSolid`（部屋のフレームのすべての命令で `SolidNo`）とほかのフィールドから結論する必要がある。
  * `Run.roomSites` を使う頭の条件つきの歩きは、`noHeads` と切ることつきの `walkC` か `walkTC`（か、自分の歩きの同じ変更）に変わり、その private の証明は
    作りなおし。ここでしたもの: `ScreenPage.roomCheck` の歩き（`roomCheckC`）と `RoomMap.mapCheck` の歩き（`mapCheckC`）。していないもの: `RoomPair`、
    `RoomBlocks`、`RoomVert`、`EntryRoutine`、`RoomPause`、`AreaKeep`、`SizeKeep`、`SideEntryRest`、`ScreenPage.entry_rest`、`RoomMusic`、`RoomCollision`、
    `EntryHeight`、`EntryHeightBig`、`EntryBuffer`、`BufferEnd`、`BufferControl`、`BufferCoin`、そして `SiteOK` を証明するパート d の歩き（`LoopTime`、
    `FirstClass`、`HeadSide`、`ReadTiles`）。
  * `HeadSide`（`Xbit`）には `SolidNo` より多くが要る: 頭のオフセットなしで切るその歩きは失敗する（上）。そのためのフィールドは、`HeadFree` がそこでするように、
    頭の読みを横の土管のマスの外に保つ必要がある。
* 部屋のレンガを突く小さいプレイヤーは、どの探索でも見つからなかった: ブロックの底は床の上、ブロックの上のレンガには届かない（頭のための読みでの一番小さい高さは
  45 px）、ブロックの一番上の行の中では、上がるとき小さいプレイヤーの頭はコインの行にある。

## ほかのパートから使うもの

* パート c: `RoomMap`（`walkT` の部分: `stepT`、`tilesB`、`cleanS`、`finT`、`s_stepT`、`tiles_of_sim`、`clean_of_sim`、`start_of_rows`、`clean_of_GB`、
  `roomGB`、`knownT`、`TilesIn`）、`SideFrame.bumpAt`、`PipeWrites.headAt`。
* パート d: `ScreenPage`（`walkS` の部分、`room_step` と `room_leaves` の部分、`roomCheck` の部分）、`ReadTiles`（`ReadH`、`HeadFree`、`ZeroIn`、`ReadIn`、
  `headSub`、`readH_of_free`）。
* 循環はない: `HeadUse` を使うものはまだない。
