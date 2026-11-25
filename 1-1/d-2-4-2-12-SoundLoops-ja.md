[← Back](README-ja.md) | [English](d-2-4-2-12-SoundLoops.md) | [Japanese](d-2-4-2-12-SoundLoops-ja.md)

# 部屋の歩きでの音のルーチンのループ

**主張.** 部屋のフレームのうち、画面のバッファのレコードのクラスで始まるもの（[画面のバッファのレコード](d-2-4-2-2-BufferRecords-ja.md)）では、アイドルループ以外の命令はすべてフレームの終わりの 6000 ドット以上前に走る。これらのフレームでは音のルーチンに何も仮定しない。

これは証明した。ROM の検査は [ループの後ろへのジャンプからの時間](d-2-4-2-4-LoopTime-ja.md) のもので、その歩き (ii) と (iii) は音楽のハンドラの状態を 3 か所で分け、時間をどこでも抑えない。フィールド `roomLateS` はなくなった。新しいフィールドはない。フィールド `roomLateU` は変わらない。

`tr_n(j)` はフレーム `n` の `j` 命令後の機械。`pc`、`dot` はそのプログラムカウンタとフレームの中のドット。`U(n)`、`InPat`、`RestB` は [画面のバッファのレコード](d-2-4-2-2-BufferRecords-ja.md) と [ループの後ろへのジャンプからの時間](d-2-4-2-4-LoopTime-ja.md) のもの。`q`、`e`、`o` はイベント音楽のキュー、イベント音楽のバッファ、矩形波 1 の曲の中のオフセット。`Cov(f)` は、`A` が覆うどの機械も、片 `f(A)` のどれかが覆うこと。

## 命題

```
sndSplit(A)  :=  q の一番下の立っているビットで A を分けた片        pc(A) = mq   のとき（音楽のハンドラの q の読み込み）
                 e の勝利の音楽のビットで A を分けた 2 つの片       pc(A) = eb   のとき（終わった曲を調べる e の読み込み）
                 o の値で A を分けた 256 の片                     pc(A) = fs   のとき（矩形波 1 の取り出し）
                 [A]                                            それ以外
cov_sndSplit :  Cov(sndSplit)
splitR       :=  EraseRange の分け方のあとに sndSplit              （covF_splitR、spent_splitR）

noQ(pc)      :=  false                     どの m でも LateS(noQ, D, m)     （lateS_noQ）
walk2B, walk3B : 歩き (ii)、(iii) を splitR と noQ での抑え、つまり抑えなしで      （walkChkS）
walk3H       :=  walk3B(L₆ の最初の 3 つのパターン) ∧ walk3B(残りのパターン)

rec_frame2B  :  recCheckB(T, L, L₆),  RoomCond(r, K_M, m),  InCls(T, m),  InPat(0, L, m),   ∀ j, HeadFree(tr(j))
                →  (∀ j, SiteX(tr(j)))  ∧  (InPat(0, L, frame(m, i)) ∨ InPat(6, L₆, frame(m, i)))
rec_frame3B  :  同じで InPat(6, L₆, m) から。フレームの終わりのクラスはない

loop_sites_of_rows :  ラウンド 37 と同じで、仮定  ∀ n ∈ [b, a),  ¬U(n)  →  ∀ j, LateS(sndQ, tr_n(j))  がない
```

`SiteX` は前と同じく `SiteOK` から `Xbit` を除いたもの。`rec_frame2B` と `rec_frame3B` は `RestB(sndQ)`、つまり `LateS(sndQ) ∧ HeadFree` をとっていた。今は `RestB(noQ)` で、その時間の部分は `lateS_noQ` で成り立つ。

`chg` のフィールド（すべての `n ∈ [b₁, a₂)` とすべての `j` について）:

```
roomLateS  :  ¬U(n)  →  LateS(sndQ, tr_n(j))          なくなった
roomLateU  :  U(n)   →  LateS(scrQ, tr_n(j))          変わらない
```

Lean: `Theorems/SoundLoops.lean`（`SndD`、`sndSplit`、`cov_sndSplit`、`spent_splitAll`、`spent_sndSplit`、`covF_then`、`spent_then`、`findAbs`、`findPair`、`brTarget`、`sndData`、`sndData_idx`、`splitS`、`splitR`、`covF_splitR`、`spent_splitR`、`forgetS`、`advS`、`aidsS`）。`Theorems/LoopTime.lean`（`noQ`、`lateS_noQ`、`walkChkS`、`walk3H`、`walk3H_of`、`walk3H_mem`。変えたもの: `walk2B`、`walk3B`、`recCheckB`、`recCheckB_of`、`recB_parts`、`xJ_of`、`rec_frame2B`、`rec_frame3B`、`loop_sites_of_rows`）。`Theorems/Route.lean`（フィールド `roomLateS` を除いた。`ChangesK.roomSites`）。非公開: `Proof/SiteMusic2.lean`、`Proof/SiteMusic3.lean` と新しい `Proof/SiteMusic5.lean`（歩き (iii) の 2 つの半分）、`Proof/SiteMusic.lean`。ROM を使わない定理の公理は `propext`、`Classical.choice`、`Quot.sound` だけ。

## しくみ

**歩きが抑えを必要としたわけ.** 歩きは各命令のサイクルを最後のドット `hi` に足す。抑えがまったくないと、歩き (ii) の探索は 155,430 の状態を持ち、そのうち音のルーチンのコードの 19,148 で `hi` が上限（`L` = 83,342）になる。どれも音楽のハンドラの 3 つのループから来る。そこでは歩きは回数を知らない:

1. **曲のヘッダの探索** は、立っているビットが出るまで音楽のキューを右にシフトする。ここには「キューは 0 でない」という分岐のあとでだけ来る。歩きはキューを知らない（穴に落ちたときのコードがキューに書くかもしれない、[RoomMusic](d-2-5-1-RoomMusic-ja.md)）。分岐をとっても、シフトしたバイトが 0 とわかっている片が残る。その片はいつまでもシフトする。
2. **終わった曲の戻り** は、イベント音楽のバッファの勝利の音楽のビットを `AND #` で調べ、立っていれば同じ探索で曲をもう一度読み込む。ビットを知らないと、ここでもバイトが 0 の片が残る。
3. **矩形波 1 の取り出し** は、矩形波 1 のオフセットで曲のデータを読み、読んだバイトが 0 のあいだ続ける。歩きは曲のポインタを知る（[RoomMusic](d-2-5-1-RoomMusic-ja.md) の音楽の表から）が、イベントの曲の状態ではオフセットを知らない。だから読むバイトを知らず、ループはいつまでも続く。

本物の走りでは曲のデータがこれらのループを終わらせる。4 つ目のループ、ノイズの取り出しは、部屋のエリア音楽のバッファが持たない曲でだけ走り、歩きはそのビットを知っている。

**3 つの分け方**（`sndSplit`、各場所の一歩の前）:

* キューの読み込みで: キューを一番下の立っているビットで分ける（`EraseRow.zsplitL`）。各片はキューが 0 かどうかを知り、0 でなければその一番下の立っているビットとその下のビットを知る。ヘッダの探索はそのビットで終わる。
* 終わった曲を調べるイベント音楽のバッファの読み込みで: その勝利のビットで分ける（`splitBit`）。すると `AND #` がわかり、もう一度読み込む曲もわかる。
* 矩形波 1 の取り出しで: オフセットを 256 の値に分ける（`PipeEntryRule.splitAll`）。各片はわかったバイトを読むので、ループは曲のデータが 0 でないバイトのところで終わる。

どの分け方も覆い: 状態が覆うどの機械も、その片のどれかが覆う（`cov_sndSplit`）。片は状態のほかの部分を保つ（`spent_sndSplit`）。場所は ROM のコードから見つける: 音楽のハンドラの最初の命令（シンボル `MusicHandler`）。`CMP #` が続くイベント音楽のバッファの `LDA abs`。そのあとの `AND #` のオペランド。矩形波 1 のコードの中（`HandleSquare1Music` から `HandleTriangleMusic` まで）で、オフセットの `INC zp` が続くその `LDY zp`。そのあとの `BNE` の飛び先、つまりループの終わり。

**探索.** 取り出しのループのあと、探索はオフセットとレジスタを忘れる（`forgetS`、`aidsS`）ので、256 の片はまた合わさる。探索は片をしまう前にループを通して進める（`advS`）。これは証明の一部ではない: 歩きが探索の見つけた表を調べる。

**歩き (i) と (iv) は抑えを残す.** これらは歩きが知らないバッファから始まり、画面の更新のループでも時間を抑える。抑えを画面の更新のループだけにして音楽の分け方を入れると、歩き (iv) の探索は 419,560 の状態を持ち、そのうち 2 つがスプライト 0 のフラグを待つところで上限になる: 画面の更新のドット 9,000 での抑えから、音のルーチンとタイマーのあとの歩きの上界がフラグの立つドットを過ぎ、歩きは次のフレームまで待つ。画面の更新の抑えをドット 8,000 にしても、歩き (iv) の同じ 2 状態と歩き (i) の 2 状態は次のフレームまで待つ（そのとき音、パッド、ポーズの終わりでの上界は 14,426 と 14,423）。だから歩き (i) と (iv) は `scrQ` のままで、フィールド `roomLateU` は前のまま。ラウンド 39: 歩き (i) と (iv) もこの分け方をとり、画面の更新のループでだけドット 7,500 に抑える。`roomLateU` はそのループだけを求める（[フレーム U での音のルーチンの時間](d-2-4-2-13-SoundTime-ja.md)）。

**大きさ**（プログラムとしての探索。`d20snd`。ほかの仕事が走っているときの時間）:

| 歩き | 抑え | 分け方 | 探索: 状態 | アイドルループ以外での最大の `hi` | 音、パッド、ポーズの終わりでの最大の `hi` | 時間 |
|---|---|---|---|---|---|---|
| (ii) | なし | なし | 155,430 | 83,342（上限） | 83,342 | 86 秒 |
| (ii) | なし | 3 つ（探索は `advS` なし） | 212,424 | 53,679 | 9,510 | 48 秒 |
| (iii) | 音の後ろへのジャンプで（ラウンド 37） | なし | 815,558 | 56,823 | 12,654 | 279 秒 |
| (iii) | なし | 3 つ | 732,253 | 53,466 | 9,297 | 288 秒 |
| (iv) | 画面の更新のループで、ドット 9,000 | 3 つ（探索は `advS` なし） | 419,560 | 83,342（2 状態） | 15,426 | 161 秒 |
| (iv) | 画面の更新のループで、ドット 8,000 | 3 つ | 261,068 | 83,342（2 状態） | 14,426 | 96 秒 |
| (i) | 画面の更新のループで、ドット 8,000 | 3 つ | 240,804 | 83,342（2 状態） | 14,423 | 93 秒 |

歩きの検査をネイティブで（`d20walks`、非公開の証明と同じ。ほかの仕事が走っていて負荷は約 12）: 歩き (ii) 106 秒（ラウンド 37 の歩き (ii) は最後の全体のビルドで 49 秒）。歩き (iii) は 1 つで 416 秒、同じ走りでラウンド 37 の歩き (iii) は 248 秒。だから歩き (iii) はパターンを 2 つに分けて調べ、lake が同時にビルドする 2 つの非公開のファイルにした: 156 秒と 236 秒。

## 本物のフレームで測ったこと

`buffer-ctl-check FM2 100 d20real`: ムービーの部屋のフレームと、そこからの自分の走り（ランダムな入力、小さい 100 本と大きい 100 本、それぞれ 600 フレームまで）。

| 走り | フレーム | `U` のフレーム | `U` でないフレーム（`roomLateS` を仮定していた） | その上の音のルーチンの後ろへのジャンプ: フレームあたり、最大のドット |
|---|---|---|---|---|
| ムービー | 111 | 14 | 97 | 4 まで、3,946 |
| 自分の走り、小さい | 55,153 | 486 | 54,667 | 5 まで、4,460 |
| 自分の走り、大きい | 52,883 | 567 | 52,316 | 6 まで、4,544 |

測ったすべてのフレーム（108,147）の始めで、イベント音楽のバッファと 2 つの音楽のキューは 0 で、曲は部屋の曲。歩きは、歩きが除けない状態も追う: 急ぎの音楽と、知らないキューが読み込む曲。

## ほかのパートから使うもの

* パート d: `RoomMusic`（音楽の表 `T`、`regM`、`ix`、`emq`）、`EraseRange`（`walkCheckV`、`CovF`、`splitD`、`splitData`、`covF_splitRom`、`spent_splitRom`、`forgetV`、`aidsV`、`advAt`）、`EraseRow`（`zsplitL`、`cov_zsplitL`、`spent_zsplitL`、`spent_splitBit`）、`LoopTime` と `BufferRecords` の残りは前と同じ。
* `PipeEntryRule`（`splitAll`、`cov_all`、`findOp`）、`TaintRun`（`splitBit`、`cov_bit`）、`EraseSplit.SpentKeep`。
* 循環はない: どれも `roomSites`、`Run.roomSites`、`chg` のフィールドを使わない。

## ルートで変わったこと

* なくなったフィールド: `roomLateS`。
* `LoopTime.loop_sites_of_rows` は `U` でないフレームに仮定をとらない。`ChangesK.roomSites` が渡すフィールドが 1 つ減った。`route_1_1` の結論は今も `1748 + j ≤ L`。
* `LoopTime.recCheckB`（`RoomChecks.buffer` が求める）は歩き (iii) を 2 つの半分で求める（`walk3H`）。

## 仮定（Lean で証明していないもの）

* `roomLateU`（ラウンド 38 では変わらない）: 部屋の最初のフレームと、画面のバッファの制御 6 で始まるフレームの次のフレームで、画面の更新のレコードのループと音のルーチンの後ろへのジャンプがドット 9,000 までに走る。ラウンド 39: 画面の更新のループのものだけが、ドット 7,500 までに（[フレーム U での音のルーチンの時間](d-2-4-2-13-SoundTime-ja.md)）。
* `roomReads`、`roomRead`、`roomOff₆` は前と同じ。

## 再現

```
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20snd:ii:none            # 歩き (ii) の探索、抑えなし、分け方なし（測っただけ）
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20snd:iii:none:split:9000000   # 歩き (iii) の探索、分け方あり、抑えなし
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20snd:iv:scr:split:9000000     # 歩き (iv)、抑えは画面の更新のループだけ
.lake/build/bin/smbrta buffer-ctl-check FM2 1 d20walks:23                 # 歩き (ii) と (iii) の検査をネイティブで。x、y は (iii) の半分
.lake/build/bin/smbrta buffer-ctl-check FM2 100 d20real                  # 4 つのフィールドを本物のフレームで
```
