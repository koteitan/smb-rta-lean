[← Back](README-ja.md) | [English](e-2-10-3-30-TimerZero.md) | [Japanese](e-2-10-3-30-TimerZero-ja.md)

# 操作中のどのフレームでもタイマーの主な制御は 0 のまま

フィールド `Moves.stop` の場合 B（[補正が止めるフレームは画面の左端で終わる](e-2-10-3-23-StopClamp-ja.md)）は、横の当たりのタイマーが押し戻しの値で終わったフレームのあと、画面の左端より左で始まるフレームです。その証明には、どのフレームでもタイマーが進むこと、つまりタイマーの主な制御（`TimerControl`）が 0 であることがいります（第 36 ラウンド）。第 38 ラウンドは、このバイトを追う `CtrlKeep` の歩きが割り込みのタイマーの処理で失敗することを見つけました。ここでは 3 つの歩きで、このバイトが 0 で始まる操作中のフレームは 0 で終わることを示します。パート e の走りのフレームでは、タッチのフレームまでのどのフレームも、数えても数えなくても、このバイトが 0 で始まります。操作を得たときのバイトは箱の機械のもので、横の土管の変化の行がそれを知り、そこで 0 です。フィールド `Moves.stop` はまだ変わりません。

**主張（第 41 ラウンド）.** 次のように書きます。

```
tc(m)       = m でのタイマーの主な制御
Inv(m)      = AreaInv.Inv: 操作を得たときのエリアのデータのポインタと、偶数のエリアの読み込みの 4 つの位置
MissA(m)    = m での添え字かポインタを通した書き込みは、エリアのデータのポインタのどちらのバイトも書かない
StairIn(m)  = 階段が行の表を読むところで、Y は数えの始めの値より小さい
n₀          = プレイヤーの処理に初めて来るところ。R = スクロールの処理の呼び出し（PlayerSubs）
```

1. `TimerZero.frame_tc`: `m` からのフレームが `AreaInv.frame_inv` の仮定を満たすとします（操作中の待ちのループで始まり、どの命令も `FrameKeep.guardE` の `CleanK` を満たし、処理、モード、タスクをアドレスで書かず、エリアの値、`SideAcross.FactsAt`、ジャンプ台のバイト 0、`Inv(m)`、どの命令でも `StairIn`、R からは `MissA`）。そのとき

```
tc(m) = 0  →  tc(frame m i) = 0
```

2. `TimerZero.keep_noCutT`: tc = 0 で始まり、プレイヤーの処理に来ない操作中のフレームは tc = 0 で終わる。
3. `SurfaceFrames.OnFrames` のフレームで（`seq j` は数えるフレーム `j` の終わり、`fm j` はその始め）、ROM の確かめ `TimerZero.check` のもとで:

```
OnFrames.tcAll   : tc(seq 0) = 0  →  ∀ j < g,  tc(seq j) = 0
OnFrames.tcStart : tc(seq 0) = 0  →  ∀ j, 1 ≤ j ≤ g  →  tc(fm j) = 0
OnFrames.tcFrames: tc(seq 0) = 0  →  ∀ n < ix g,  tc(all n) = 0      （タッチのフレームまでのどのフレームでも、数えても数えなくても）
OnFrames.tcLag   : tc(seq (j − 1)) = 0  →  tc(fm j) = 0          （あいだの数えないフレーム）
OnFrames.frameTC : Inv(fm j) ∧ tc(fm j) = 0  →  tc(seq j) = 0     （数えるフレーム 1 つ、j < g）
OnFrames.tcRun   : Start(seq 0) ∧ tc(B.m) = 0  →  ∀ n < ix g,  tc(all n) = 0
```

4. 操作を得たとき（`tc_of_start`）: `Start` に新しい部分 `tcB`、tc(m) = tc(B.m) があり、`start_of_state` が横の土管の変化の行からそれを証明します: `rowStart` は、操作のある行のどの状態もこのバイトを `B.m` の値で知ることも求めます。ROM で: 行の 2,280 の状態のうち操作のある 4 つはそれを 0 として知り（ネイティブの試し）、tc(B.m) = 0 です（`timer_zero_box`、`native_decide`）。

数えるフレームでの `frame_tc` の仮定は、`OnFrames.frameInv` がすでに使うフィールドと定理から来ます: `keep.cleanE`、`keep.noStore`、`OnFrames.arrive`、`AreaRun.facts`、`state.spring`、`OnFrames.lagKeep`、フィールド `areaW`、パート f の `stairRow`（`AreaRun.stair`）。それぞれの始めの `Inv` は第 39 ラウンドの `OnFrames.invAll` と `OnFrames.invLag` です。操作を得たときのバイトは `Start` から来ます（4）。

新しい定理の公理: `propext`、`Classical.choice`、`Quot.sound`。ゲームのデータはありません: バイトは記号です。

**証明.** TaintRun の抽象機械の 3 つの歩きで、フレームの部分ごとに 1 つです。

* 歩き 1: フレームの始めから、プレイヤーの処理に初めて来るところまで、またはそこに来ないフレームの終わりまで。バイトを追う `CtrlKeep` の歩き（`CtrlKeep.walkR`。バイトの `DEC` で失敗する）で、`CtrlKeep` の 4 つの始めに、バイトが 0 と知られていることを加えたもの（`startT`）から歩きます。タイマーの処理はバイトをロードし、0 かで分かれます。バイトが 0 と知られていれば、歩きはバイトを減らさない分かれだけをとります。表は、これらの始めからの探索の表です（`tableT`、10,484 の状態）。`cut_or_endT` は、そのような始めからの `CtrlKeep.cut_or_end2` です。来たところでバイトはまだ追われているので、始めと同じです（`keep_cutT`）。来ないフレームの終わりでも同じです（`keep_noCutT`）。
* 歩き 2: プレイヤーの処理からスクロールの処理の呼び出しまで。バイトを追う `PlaceKeep` の歩きです（`checkP`。`AreaInv.keep_subsI` が 4 つの位置にするのと同じ）。
* 歩き 3: スクロールの処理の呼び出しからフレームの終わりまで。`AreaInv` の歩き（城の分け、`MissA`、`StairIn`）で、始めにバイトが 0 と知られ（`startWT`）、フレームの終わりで 0 と知られていることを求めます（`finIT`）。バイトは歩きの守りに入っていません。だから歩きが行き先を知らない書き込みはバイトを忘れさせ、そのとき終わりで失敗します。バイトは、歩きが外れると示す添え字を通した書き込みのあとに歩きが引き継ぐバイト（`fbT`、`SideAcross.fixP`）と、探索が忘れないバイト（`searchWT`）に入っています。処理のバイトをアドレスで書く書き込みは道を切ります。けが、死、大きさの変化の道は、このバイトを置く前に処理を書くので、その書き込みには来ません。

**測ったこと.**

| 確かめ | 何を | 結果 |
|---|---|---|
| ネイティブの試し（下書き） | 歩き 1 の探索、`ctrlCheckT`、`checkP` | 10,484 の状態、失敗 0。true（0.3 秒）。true（0.8 秒） |
| ネイティブの試し（下書き） | `AreaInv` の探索の正規化のままの歩き 3（表の状態でバイトを忘れる） | false: 表の 299,815 の状態のうち 299,700 でバイトが 0 と知られていない |
| ネイティブの試し（下書き） | 探索と `fixP` に `fbT` を使う歩き 3 | 299,771 の状態、バイトが 0 と知られていないもの 0。`checkWT` true（39.8 秒）。`TimerZero.check` true（43.2 秒） |
| ネイティブの試し（下書き） | 横の土管の変化の行（`SideChangeSound.rowsOf`）: 操作のある状態は `B.m` の値でバイトを知る | 2,280 の状態、操作のあるもの 4、4 つとも 0 として知る（20 秒） |
| 私的な証明 `Proof.TimerZero`（`prove.py`） | `native_decide` での `timer_zero_check`、`timer_zero_box` | true。`prove.py` EXIT 0。`Proof.TimerZero` は 42 秒から 122 秒で作れる（負荷のある機械で） |
| `phase-frames-check FM2 100` | パート f の走りで、タッチのフレームまでの、タイマーの主な制御が 0 でなく始まるフレーム: 動画、2 フレームごとに一時停止する動画、でたらめな入力 | 240 のうち 0、101,040 のうち 0、58,172 のうち 0 |
| `surface-frames-check FM2 200`（第 37、39 ラウンド） | タイマーの主な制御が 0 でなく始まるフレーム | 239,510 のうち 0 |

**ここで証明していないこと.**

- `Moves.stop` の場合 B。どのフレームでもバイトが 0 なら、一時停止で終わらないどのフレームでもタイマーは進みます。だから横のタイマーが 16 で終わるそのようなフレームは、そこで 16 を書いたか、17 で始まったかです。証明にはまだ次がいります: フレームをまたぐ横のタイマーの上限（高々 16: アドレスでそれを書くのは押し戻しだけで、16 を書く）。押し戻しからフレームの終わりまで速さを追う歩き（押し戻しは速さに 0 を書く）。それで場合 B の前のフレームが速さ 0 で終わることがわかります。そして、速さ 0 からのフレームはスクロールの処理の呼び出しの前に 1 px より少なくしか動かないこと。フィールドは変わりません。
- `clampR`（フレームをまたいでスクロールの止めが 0）。同じ 3 つの歩きでスクロールの止めを追えますが、プログラムはそれを 5 つのところでアドレスで書きます（スクロールの止めのエリアのオブジェクト、画面の下への落下、旗ざお、レベルの終わり、ワープゾーン）。歩きは、本当のフレームがそのどの道をとるかを知りません。スクロールの止めは、まだ `Syms` の記号でもありません。試していません。

**ファイル:** 新しい `Theorems/TimerZero.lean`。`Theorems/SurfaceFrames.lean`（`tcBytes`、`Start` の部分 `tcB`、`rowStart`、`start_of_state`）。`Main.lean`（私的なファイル `Proof/TimerZero.lean` の新しい生成 `genTimerZero`、`gen-proofs` が呼ぶ）。`OnFrames` と `Moves` のフィールドは変わらず、ルートはまだこれらの定理を使いません。

**第 42 ラウンド.** ルートはいまこれらの定理を使います（[横のタイマーは押し戻しの値より大きくならず、その値で終わるフレームは速さ 0 で終わる](e-2-10-3-31-SideBound-ja.md)）: `Moves.stop` の場合 B には、どのフレームでもタイマーが進むことがいります。フレームでの定理（`OnFrames.tcLag`、`frameTC`、`tcAll`、`tcStart`、`tcFrames`、`tc_of_start`、`tcRun`）は、`OnFrames.stopAt` のある `Theorems/SurfaceFrames.lean` へ移りました。`Theorems/TimerZero.lean` には歩きが残り、もう `SurfaceFrames` を import しません（バイトの位置は `PhaseFrame` からとらず、書き出す）。`TimerZero.check` と tc(B.m) = 0 は `numbersCheck` の部分です（`AreaRun.tz`、`AreaRun.tc₀`）。だから私的なファイル `Proof/TimerZero.lean` とその生成 `genTimerZero` はなくなりました。
