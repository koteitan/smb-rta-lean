[← Back](README-ja.md) | [English](e-2-10-3-28-AreaCastle.md) | [Japanese](e-2-10-3-28-AreaCastle-ja.md)

# エリアの読み込みがエリアのデータを読むフレームでの城の始めの行

第 36 ラウンドは、城の行のループにフィールド `castleRow` を加えました（[フレームをまたいで残る 2 つのバイトと城の始めの行、横のタイマーに届きうる書き込み](e-2-10-3-26-SideAcross-ja.md)）: ループの頭で行は高々 10 です。第 37 ラウンドは、それが成り立つわけを測りました: 地上ではエリアのデータのポインタは 1 つの値で、読み込みのデータの中の位置は偶数で、エリアのデータの偶数の位置にあるどの城のオブジェクトも高々 10 の行から始まります。ここでは 1 つのフレームを歩く歩きが、読み込みの読みとロードがそのようなすべてのフレームで行を証明します。フィールドはほかのフレームでだけ求めます。

第 39 ラウンド: フィールド `castleRow` はなくなりました。どのフレームもポインタを保ち、位置を偶数に保つので、行はどのフレームでも定理です。ルートは `castle_frame` をもう使いません（[フレームをまたぐエリアの読み込みのポインタと位置、どのフレームでも城の始めの行](e-2-10-3-29-AreaInv-ja.md)）。

**主張（第 38 ラウンド）.** 次のように書きます。

```
m0           = 操作を得たときの機械（地上）
z, p         = エリアのデータのポインタ（ゼロページの位置。上のバイトは次）と、m0 でのその値
a            = エリアのデータの位置（AreaDataOffset）
o            = 3 つのオブジェクトの位置（AreaObjOffsetBuffer: o, o+1, o+2）
e            = p にあるエリアのデータで、終わりの印のある最初の偶数の位置（終わりの印は、読み込みのループの z を通した
               最初の読みのあとの比較の値）
Good(m)      := (m が LDA (z),Y を行う                       → m[z] + 256·m[z+1] = p)
              ∧ (m が LDY a を行う                            → m[a] は偶数 ∧ m[a] ≤ e)
              ∧ (m がデコーダの LDY o,X にある ∧ X(m) < 3 → m[o+X] は偶数 ∧ m[o+X] ≤ e)
CastleRow(m) := pc(m) = CRendLoop → X(m) ≤ 10
```

`AreaCastle.placesOf sy m0` は z、p、a、o、e と読み込みの場所を、記号とプログラムと m0 から見つけます。

1. `AreaCastle.castle_frame`: `m` からのフレームで、操作のある状態で始まり、`FrameKeep.guardE` の `CleanK` を満たし、ルーチン、モード、タスクをその位置で書かず、`AreaOK v` のものをとります。`n₀` をプレイヤーのルーチンにある最初の命令とします。スクロールの処理の呼び出しからあとのフレームのどの命令も `Good` なら、そこからフレームの終わりまで行は高々 10 です:

```
(∀ k n, n₀ ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(m) → Good(trace n))
  → ∃ kq > n₀,  pc(trace kq) = PlayerSubs ∧ frame(trace kq) = frame(m) ∧ (∀ j, n₀ < j < kq → pc(trace j) ≠ PlayerSubs)
                ∧ ∀ j ≥ kq, frame(trace j) = frame(m) → CastleRow(trace j)
```

   ROM での確かめは `AreaCastle.check sy m0 v (placesOf sy m0)` で、`numbersCheck` にあります（`Numbers.castleC`、`AreaRun.cc`）。
2. `OnFrames` のフィールド `castleRow` に新しい前提があります: スクロールの処理の呼び出しのあとに `Good` でない命令があるフレーム。

```
castleRow : ∀ j, 1 ≤ j → j < g → side(seq j) ≠ t₁₆ →
              (∃ k n, arrAt ≤ k ≤ n ∧ pc(trace k) = PlayerSubs ∧ frame(trace n) = frame(fm j) ∧ ¬Good(trace n)) →
              ∀ k n, arrAt ≤ k → k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → CastleRow(trace n)
```

3. `OnFrames.castleRowAt` は第 36 ラウンドのフィールド（前提なし）です。`Good` でない命令のあるフレームではフィールドです。ほかのフレームでは `castle_frame` で、フレームはスクロールの処理の呼び出しに 1 度だけ来ます（`GuardE.subs_onceE`）。`OnFrames.sideWAt` はフィールドの代わりにこれを使います。

新しい定理と変えた定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません: バイトとルーチンは記号で、場所はプログラムの中で見つけ、ポインタの値は m0 から、終わりの印はプログラムから読みます。

**歩き.** スクロールの処理の呼び出しから（`AfterKeep` の最初の歩きから）フレームの終わりまで歩きます。フレームをまたいで何も持ちません。`Good` によって次のことができます（`AreaCastle.cov_spC`）:

- z を通した読みで、ポインタを p にする。
- a のロードで、位置を 0 から e までの偶数の値に分ける。
- デコーダのオブジェクトの位置のロードで、a を忘れ、オブジェクトの位置を 0 から e までの偶数の値に分ける。
- オブジェクトの長さのロードで、そのビット 7（オブジェクトが新しいかどうか）を分ける。読み込みのその 2 つの確かめが合うように。

ポインタと位置を知っていれば、読み込みがエリアのデータを読むとプログラムのちょうどのバイトが得られます。そのため歩きは、読み込みがどのオブジェクトを解くか、振り分けがどのルーチンを呼ぶか、城のルーチンでは行を知ります。状態がまとまるように、読み込みのループがデコーダを呼んだあと、城のでないルーチンへの振り分け、新しくないオブジェクトでのループの分かれ道で 4 つの位置と `Y` を忘れ、ループの長さの確かめで 4 つの位置を忘れます。ループの頭で行を確かめます（`okC`）: エリアのデータの e までの偶数の位置にある城のオブジェクトで、10 より上の行から始まるものはありません。上限 e は、歩きを終わりの印のあとのバイトに入れません。

表を作る探索は証明の一部ではありません: 141,699 の状態です。確かめはネイティブで約 22 秒かかります（数秒より長い）。`Proof.PoleJoin` の `numbersCheck` で 1 度だけ走ります。そのキーは、読み込みのコードの中で `X`、`Y`、場所、振り分けが足す 2 つのゼロページのバイト、場所の長さのビット 7 を分けます。

**フィールド.** 変えたもの: `OnFrames.castleRow`（スクロールの処理の呼び出しのあとに `Good` でない命令があるフレームでだけ求める）。なくなったもの: なし。新しいもの: なし。

**測ったこと.**

| 確かめ | 何を | 結果 |
|---|---|---|
| `surface-frames-check FM2 200` | スクロールの処理の呼び出しのあとに `Good` でない命令があるフレーム（新しい測り）、`castleRow`（いまはそのフレームでだけ求める） | 終了コード 0（1:24:44、1.1 GB）: 8 組、239,510 フレーム。`Good` でない命令のあるフレームは 0 で、`castleRow` を求める測ったフレームはない。失敗は 0。ほかの出力は第 37 ラウンドと同じ |
| `edge-real FM2 256` | 第 37 ラウンドと同じ | 終了コード 0（59:24、72 MB）: 時間のほかは第 37 ラウンドと同じ出力 |
| `route-check`（TAS、1089 `02808080`、996 と第 23 ラウンドのジャンプの走り）、`up-clean-u`、`keep-frames-check 100`、`pos-keep-real 64`、`collide-real 200`、`pos-after-real 200` | 第 37 ラウンドと同じ | すべて終了コード 0。時間のほかは第 37 ラウンドと同じ出力 |

**ファイル:** 新しいもの `Theorems/AreaCastle.lean`（`walkC`、`tableOKC`、`LiveC`、`cover_liveC`、`live_stepC`、`okC_all`、`CP`、`Good`、`goodB`、`splitAt`、`even0`、`evenAt`、`with7`、`splitBit`、`setPtr`、`forgetK`、`forgetO`、`oldObj`、`spC`、`cov_spC`、`okC`、`okC_row`、`findJsr`、`wordAt`、`placesOf`、`fbOf`、`keyC`、`searchC`、`cCfg`、`atC`、`cfgPC`、`check`、`castle_frame`）。変えたもの: `Smbrta/Syms.lean` と `tools/smb-symbols.txt`（11 の記号: `AreaData`、`AreaDataOffset`、`AreaObjOffsetBuffer`、`AreaObjectLength`、`ObjectOffset`、`ProcessAreaData`、`DecodeAreaData`、`CastleObject`、`WaterPipe`、`ChkLrgObjLength`、`GetAreaObjXPosition`）、`Theorems/SurfaceFrames.lean`（フィールド `castleRow`、`OnFrames.castleRowAt`、`OnFrames.sideWAt`、`numbersCheck`、`Numbers.castleC`、`AreaRun.cc`、`OnFrames.areaRun`、`movesScan`）、`Main.lean`（`surface-frames-check` の数）。
