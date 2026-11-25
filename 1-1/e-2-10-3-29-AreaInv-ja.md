[← Back](README-ja.md) | [English](e-2-10-3-29-AreaInv.md) | [Japanese](e-2-10-3-29-AreaInv-ja.md)

# フレームをまたぐエリアの読み込みのポインタと位置、どのフレームでも城の始めの行

第 38 ラウンド（[エリアの読み込みがエリアのデータを読むフレームでの城の始めの行](e-2-10-3-28-AreaCastle-ja.md)）は、エリアの読み込みが操作を得たときのエリアのデータのポインタを通して読み、偶数の位置だけをロードするフレーム（`Good`）で、城の始めの行を証明しました。ほかのフレームのためにフィールド `castleRow` が残りました。ここでは、どのフレームもこれらの事実を始めから終わりまで保ちます。だから操作を得たときから、どのフレームでもこれらは成り立ち、フィールド `castleRow` はなくなります。代わりに 1 つの命令の上のフィールド `areaW` があります: スクロールの処理の呼び出しのあと、添え字かポインタを通した書き込みはエリアのデータのポインタを書きません。

**主張（第 39 ラウンド）.** 次のように書きます。

```
m0           = 操作を得たときの機械（地上）; P = AreaCastle.placesOf sy m0
z, z+1       = エリアのデータのポインタの 2 つのバイト（ゼロページ）; p = m0 でのその値
a            = エリアのデータの位置（AreaDataOffset）; o, o+1, o+2 = 3 つのオブジェクトの位置（AreaObjOffsetBuffer）
Inv(m)       := m[z] + 256·m[z+1] = p  ∧  m[a], m[o], m[o+1], m[o+2] は偶数
MissA(m)     := m での添え字かポインタを通した書き込みは z も z+1 も書かない
StairIn(m)   := pc(m) = 階段が行の表を読むところ → Y(m) < 階段の数えの始めの値
CastleRow(m) := pc(m) = CRendLoop → X(m) ≤ 10
```

1. `AreaInv.frame_inv`: `m` からのフレームで、操作のある状態で始まり、`FrameKeep.guardE` の `CleanK` を満たし、ルーチン、モード、タスクをその位置で書かず、`AreaOK v`、`SideAcross.FactsAt`、ジャンプ台のバイト 0、`Inv(m)` のものをとります。そのどの命令も `StairIn` を満たし、スクロールの処理の呼び出しからあとのどの命令も `MissA` を満たします。`n₀` をプレイヤーのルーチンにある最初の命令とします。すると

```
∃ kq > n₀,  pc(trace kq) = PlayerSubs ∧ frame(trace kq) = frame(m) ∧ (∀ j, n₀ < j < kq → pc(trace j) ≠ PlayerSubs)
            ∧ (∀ j ≥ kq, frame(trace j) = frame(m) → CastleRow(trace j))
            ∧ Inv(frame m i)
```

2. `AreaInv.keep_noCutI`: 操作のある状態のフレームで、プレイヤーのルーチンに来ないもの（ポーズのフレーム）は、`Inv` の 6 つのバイトを保ちます。
3. `OnFrames.invAll`: `∀ j < g, Inv(seq j)`。操作を得たときは `AreaRun.inv₀` です（6 つのバイトは箱の機械のもの、`Start.areaB`。そこで `Inv` が成り立つ、`numbersCheck`）。数えるどのフレームもそれを保ち（`OnFrames.frameInv`）、そのあいだの数えないフレームも保ちます（`OnFrames.invLag`）。
4. `OnFrames.castleRowAt`: もとのフィールド `castleRow`（第 36〜38 ラウンド）を、タッチの前の数えるどのフレームでも:

```
∀ j, 1 ≤ j → j < g → ∀ k n, arrAt ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → CastleRow(trace n)
```

5. 新しいフィールド `OnFrames.areaW`:

```
areaW : ∀ j, 1 ≤ j → j < g → ∀ k n, arrAt ≤ k ≤ n → pc(trace k) = PlayerSubs → frame(trace n) = frame(fm j) → MissA(trace n)
```

**位置に上限がいらないわけ.** 読み込みはエリアのデータの位置に 2 を足し（256 を法として）、それをオブジェクトの位置に写します。だから「偶数」は保たれます。第 37 ラウンドは ROM で、0 から 254 までのどの偶数の位置でも城のオブジェクトは高々 10 の行から始まることを確かめました。歩きはループの頭で行を確かめます。だから `Inv` は位置が偶数であることだけを求めます。第 38 ラウンドの `Good` は、位置が終わりの印の位置以下であることも求めました。ここではその上限はいりません。

**歩き.**

- フレームの始めからプレイヤーのルーチンへの最初の到着まで、またそこへ来ないフレームで: 6 つのバイトのそれぞれを、`CtrlKeep` の歩きが追います（到着の前の書き込みには、歩きの知らない先のものはありません）。だからそこでのバイトはフレームの始めのものです（`AreaInv.keep_cutI`、`AreaInv.keep_noCutI`）。
- 到着からスクロールの処理の呼び出しまで: それぞれのバイトを `PlaceKeep` の歩きが追います（`AreaInv.keep_subsI`）。ポインタの 2 つのバイトでは、歩きはジャンプ台のバイトが 0 と知って始まります。プレイヤーの動きのルーチンはそのバイトから添え字をとるので、その `X` を通した書き込みの先は知られます。それがないと、歩きは動きのルーチンの画素の書き込みで失敗します（その表の 14 の状態から）。ルートでは、フィールド `state`（`CtlState.spring`）でそのバイトはどのフレームの始めでも 0 で、数えないフレームはそれを保ちます（`OnFrames.lagKeep`）。
- スクロールの処理の呼び出しからフレームの終わりまで: `AreaCastle.walkC` の歩きで、次のものをもちます。
  - ポインタを知り、守る（その `CleanK` は、`FrameKeep.guardE` の `CleanK`、`SideAcross.MissB`、`MissA` から: `AreaInv.cleanK_I`）。
  - 始めに位置が偶数と知る（`AreaInv.setI`）。
  - `SideAcross.InvB` の 2 つのバイト（`SideAcross.setB`）。
  - フレームに `MissA` と `StairIn` のほかは何も求めない分け方（`AreaInv.spI`、`AreaInv.cov_spI`）。エリアのデータの位置のどのロードと増やしでも、デコーダのオブジェクトの位置のロードでも、位置をその知られたビットが許す値に分けます。状態が合わさるところでは、位置を「偶数」に忘れ戻します。オブジェクトの長さのロードでそのビット 7 を分けます。階段が行の表を読むところで、`Y` を数えの始めの値より下に分けます（`StairIn` による）。書き込みの先が知られていてポインタのバイトであるかけらは捨てます（`MissA` による）。
  - ループの頭で行を確かめ（`AreaCastle.okC`）、フレームの終わりで `Inv` の事実を確かめます（`AreaInv.finI`）。

  `StairIn` がないと、歩きはオブジェクトの位置を失います: 階段は段の数えから行の表を読み、その数えはフレームをまたいで残ります。表の終わりより先の添え字では、`RenderUnderPart` が位置に書き込みます。それはパート f のフィールド `PoleJoin.Run.stairRow` です（第 38 ラウンド、[階段の行の表の読み](f-6-17-21-PoleStair-ja.md)）。ルートはそれを `OnFrames.areaRun`（と `quiet_upto`、`surface_of_frames`）の新しい仮定 `hS` としてパート e に渡します。`AreaRun.stair` がそれをもちます。

歩きの表を作る探索は証明の一部ではありません: 299,811 の状態（表に 203,728）。確かめは `AreaInv.check` です: 歩きの確かめはネイティブで約 38 秒、追う歩きは 2.3 秒かかります。数秒より長いです。`numbersCheck` の中で 1 回走ります（`Numbers.invC`）。第 38 ラウンドの `AreaCastle.check`（22 秒）の代わりです。

**ポインタ（`areaW`）.** `MissA` がないと、歩きはスクロールの処理の呼び出しのあとの書き込みがポインタを外すことを証明しません。ポインタを守らないと、歩きは 74 の命令で止まります（少なくとも: 探索はそれぞれで止まる）。どれも、歩きの知らない `X` か `Y` を通した書き込みで、多くは敵のコードにあります（たとえば `EraseEnemyObject` の `sta Enemy_Flag,x`、`Y` を `HammerEnemyOffset` からとるハンマーの `sta Enemy_State,y`、`Y` を `Enemy_State` からとる天秤のリフトの書き込み）。第 38 ラウンドの測りでは、表の鍵に `X` と `Y` を入れ、`ObjectOffset` を 16 より下、`CurrentPlayer` を 0 にしても（置いただけで証明していない）、そのような書き込みは 7 つ残ります。1-1 にない敵のコード（ハンマー、天秤のリフト、クッパ）です。それを証明するには、歩きは敵の種類をフレームをまたいで知る必要があります（その識別子は別のポインタを通して敵のデータから来ます）。それはしていません。だからポインタはフィールドです。`FrameKeep.Frames.cleanE`（添え字かポインタを通した書き込みは守られたバイトを書かない）と同じ種類のことを、もう 2 つのバイトについて、スクロールの処理の呼び出しのあとだけで求めます。

`areaW` は `castleRow` より弱くはありません: `castleRow` は、読み込みの読みが `Good` でないフレームでだけ行を求め、測ったフレームにそういうものはありませんでした。`areaW` は、タッチの前の数えるどのフレームでも、スクロールの処理の呼び出しのあとのどの書き込みにも求めます。1 つの命令の上の条件で、測ったどの命令でも成り立ちます。

**フィールド.** なくなったもの: `OnFrames.castleRow`。新しいもの: `OnFrames.areaW`。パート f から使うもの: `PoleJoin.Run.stairRow`（`AreaRun.stair` として）。

新しい定理と変えた定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ファイルにゲームのデータはありません: バイトとルーチンは記号か、プログラムの中で見つけたもので、ポインタの値は m0 から読みます。

**測ったこと.**

| 確かめ | 何を | 結果 |
|---|---|---|
| ROM（`AreaInv.check`） | 上の歩き | true（ネイティブで約 40 秒） |
| 操作を得たときの列 | 横の土管の出口の列の、操作のある状態での 6 つのバイト | `SideChangeSound` の列のそのような 4 つの状態も、`SideChangeEnd` の列の 4 つも、みな箱の機械の値で知っている（ポインタ = p、4 つの位置はみな偶数） |
| `surface-frames-check FM2 200` | `areaW`、各フレームの始めと終わりの `Inv`、`CastleRow`（新しい測り） | exit 0（1:38:24、2.2 GB）: 8 つの組、239,510 フレーム。スクロールの処理の呼び出しのあとにポインタへの書き込みのあるフレーム 0、`Inv` で始まらないか終わらないフレーム 0、`CastleRow` の失敗 0。ほかの出力は第 38 ラウンドと同じ |
| `edge-real FM2 256` | 第 38 ラウンドと同じ | exit 0（1:07:47、72 MB）: 出力は第 38 ラウンドと同じ（時間をのぞく） |
| `route-check`（TAS、1089 `02808080`、第 23 ラウンドのジャンプの走りで 996）、`up-clean-u`、`keep-frames-check 100`、`pos-keep-real 64`、`collide-real 200`、`pos-after-real 200` | 第 38 ラウンドと同じ | みな exit 0。出力は第 38 ラウンドと同じ（時間をのぞく） |

**証明していないこと.** `areaW`。1-1-e-2-10-3 のほかのフィールド（`collide`、`CollideS`、`posW`、`clampR`、`endKeep`）は変わりません。第 38 ラウンドの歩き（`AreaCastle.castle_frame`）は、ルートではもう使いません。

**ファイル:** 新しい `Theorems/AreaInv.lean`。変えたもの: `Theorems/SurfaceFrames.lean`（`areaBytes`、`Start.areaB`、`rowStart`、`start_of_state`、`numbersCheck`、`castleC` の代わりの `Numbers.invC`、`invB`、`invI`、`areaW` に置き換えたフィールド `castleRow`、`cc` の代わりの `AreaRun.ai`、`inv₀`、`stair`、`OnFrames.areaRun`、`OnFrames.invLag`、`OnFrames.frameInv`、`OnFrames.invAll`、`OnFrames.castleRowAt`、`quiet_upto`、`surface_of_frames`、`movesScan`）、パート f の `Theorems/PoleJoin.lean` と `Theorems/PoleParserRun.lean`（`areaRun` と `surface_of_frames` のそれぞれの呼び出しが `R.stairRow` を渡す）、`Main.lean`（`surface-frames-check` の 2 つの数え）、`Theorems/AreaCastle.lean` と `Theorems/SideAcross.lean` のコメント。
