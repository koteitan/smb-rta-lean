[English](README.md) | [Japanese](README-ja.md)

# smb-rta-lean

Super Mario Bros. speedrun facts, checked in Lean 4.

## Status

The goal for 1-1 is the item 1-1-0 of the progress tree: in every run of 1-1, 1-2 does not start before frame 1748.
Lean proves it for every run that satisfies the assumptions of `Run` (1-1-0-1, `route_1_1`).
What is left is to prove those assumptions: the 🚨 items of [the progress tree](#progress).
The top items of the tree, one for each part:

| label | proposition | |
|---|---|---|
| 1-1-0 | In every run of 1-1, 1-2 does not start before frame 1748 | 🚨 |
| 1-1-a | Mario does not enter the vertical pipe of 1-1 before frame 368 | 🚨 |
| 1-1-b | Control in the bonus room comes at least 91 counted frames after Mario enters the vertical pipe | 🚨 |
| 1-1-c | Mario enters the side pipe at least 111 frames after the first control in the bonus room (459 → 570 in the TAS) | 🚨 |
| 1-1-d | Control above ground comes at least 282 counted frames after Mario enters the side pipe, `E_b + 282 ≤ C_s` (570 → 852 on the TAS) | 🚨 |
| 1-1-e | From control above ground at frame 852, on every input Mario does not reach the pole's range by frame 1085 | 🚨 |
| 1-1-f | On every run, Mario does not enter the castle before frame 366 after control above ground (frame 1218 on the TAS) | 🚨 |
| 1-1-g | On a real run, 1-2 does not start before the first point of the 21-frame grid at or after `E + T + D + 107`, where `D ≥ 33` | 🚨 |
| 0-0-0 | Away from platforms, vines, pipes and similar objects, each real frame follows `Frame`, `hstep` and `vstep`, and Mario moves right at most 2.5 px per frame | 🚨 |

## Theorems

* By stage: [1-1](1-1/README.md), a table of its theorems by part.
* Shared by several stages: the table below.

| label | theorem | statement | status |
|---|---|---|---|
| 0-0-0-1 | [Top speed bound](0-0/0-1-TopSpeed.md) | Away from platforms, vines, pipes and similar objects, Mario never moves right by more than 2.5 px per frame. | per-routine checks: theorems; the routines being the only writers: from the disassembly |
| 0-0-0-2 | [Reach](0-0/0-2-Reach.md) | From the start of 1-1, in the open area, Mario moves right at most 2.5·n − 38.375 px in n ≥ 28 frames. | theorems under the assumptions of the top speed bound and of the horizontal frame; the TAS inputs move 2.5·n − 41.94 px |
| 0-0-0-3-2 | [A real frame and the horizontal and vertical models](0-0/0-3-2-FrameModel.md) | From the player's routine to the scroll handler, a real frame changes the horizontal state as `hstep` says, moves the position by 16·v', and changes the vertical state as `vstep` says. | proved: the movement, by a walk of two machines side by side; the vertical part, with detours where the two run apart; a frame with the pressed side masked (`move_masked`: `hstep`, or the speed 0). Checks by `native_decide`: about 2 s and 0.1 s, and 0.1 s for the masked frame. Not proved: the rest of the frame (`Clean`, `ReadFrame`), and two conditions at the player's routine for `vstep` |

Each page gives the statement, what Lean proves, the assumptions and how they were checked,
and how to reproduce it. A theorem is `Theorems/Name.lean` (the statement and how it follows from a computation) and the pages `<stage>/<part>-<number>-Name.md`, `<stage>/<part>-<number>-Name-ja.md`.

## Documents

* [Setup](docs/setup.md) — write `smbrta.json`, put the ROM in place, run `python3 prove.py` (the ROM is not included).
* [Emulator](docs/emulator.md) — the NES in Lean and how it was checked.
* [Method](docs/method.md) — models that run the game code, reachability certificates,
  relaxed models, pruned exact search.
* [The 1-1 route](docs/route-1-1.md) — the run of 1-1 part by part, and the work in progress on each part.
* [History of the progress tree](docs/progress-history.md) — what was removed, replaced, narrowed or found false, and when.

## Layout

```
Smbrta/      the library: NES (Machine, Cpu), movies, symbols, certificates, models
Theorems/    one statement (Lean) per theorem
0-0/         pages of the theorems several stages share (English, Japanese)
1-1/         the table and pages of stage 1-1 (English, Japanese)
docs/        common pages, and the 1-1 route
tools/       symbol extraction, test data, a separate place for each worker
Config.lean  where the files outside the repository are (smbrta.json; template smbrta-tmpl.json)
Main.lean    command line (`smbrta`)
prove.py     runs everything, from smbrta.json to the checked theorems
```

## Progress

How the number of the tree's items changed over the commits: [burn-up and burn-down chart](docs/burnup.html), counted with or without the items that the main theorems do not use (open the file of a clone directly; it needs no server; `python3 tools/unused_items.py` finds those items, and `python3 tools/make_burnup.py` writes the chart again).

A label is `<world>-<stage>-<part>-<number>[-<sub>]`. `0-0` is what several stages share, and part `0` is what no single part owns. Where every child of a parent is ✅, the children are folded (open them with ▶). Under a 🚨 parent the folded lines are the proved parts, and the parent's own assumptions remain.

How the tree is written:

* Each item is the proposition to be proved, written as a statement that is true or false (not a topic, not a task). ✅: proved in Lean. 🚨: not proved yet. A 🚨 item whose own statement is assumed in Lean names the assumed fields after it, as (assumed: `…`).
* The tree carries no history. What was removed, replaced, narrowed or found false, and when and how an item was proved, is in the item's page and in [the history of the tree](docs/progress-history.md).

- 🚨 1-1-0 In every run of 1-1, 1-2 does not start before frame 1748
  - ✅ 1-1-0-1 If a run satisfies every assumption of `Run`, 1-2 does not start before frame 1748
  - ✅ 1-1-0-2 If each frame from frame 0 (timer 401, phase 2) follows the rule of its kind, `E = C_s + c + j`, `401 ≤ T + Σ⌈Pᵢ/24⌉` and `(c_E + E) mod 21 = (3 + j) mod 21`
  - ✅ 1-1-0-3 If each frame after the castle entry follows the star flag's rule, `D ≥ 33` and 1-2 does not start before frame `E + T + D + 107 + ((c_E − T − D) mod 21)`
  - ✅ 1-1-0-4 Where two parts meet they read the same machine of `base`: at frame 1, at control in the room, at the side pipe's entry and at control above ground
  - 🚨 1-1-0-5 Frame 0 begins with the timer at 401 and the phase 2, and each frame from frame 0 to the castle entry `E` follows the rule of its kind, the kinds in the order of the parts
    - 🚨 1-1-0-5-1 Each frame from frame 0 to the castle entry `E` changes the timer and the phase as the rule of its kind (play, auto, setup, lag) says (assumed: `step`)
    - 🚨 1-1-0-5-2 Each frame from frame 0 to the castle entry `E` is a `lag` frame or has the kind of its place in the order of the parts (assumed: `plan`)
      <details><summary>3 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-0-5-2-1 If each frame from control above ground to the castle entry `E` is a `lag` frame exactly when it ends paused (`LagUp`), `E` is the counted frame `c` of `pole`
        - ✅ 1-1-0-5-2-1-1 With `KeepsPhase` and the master timer control 0 at control, each frame above ground up to the touch's frame keeps the phase exactly when it ends paused, and else moves it by the clock's rule
        - ✅ 1-1-0-5-2-1-2 With `FirstCastle`, `E` is the first frame from `b₂` that ends with the castle flag, and no frame up to the touch's end has the castle flag

      </details>
    - ✅ 1-1-0-5-3 If the machine after Start on the title meets `Press`, then with any input frame 0 begins with the timer at 401, the phase 2 and no hurry-up music, and the speed at control is 0
    - 🚨 1-1-0-5-4 The machine after the frame that leaves the title with Start meets the condition `Press`
      - 🚨 1-1-0-5-4-1 On a run with Select before the press, a press after frame 2123 or a reset, the machine after the press meets `Press` (assumed: `title.boot.press`)
        <details><summary>3 lines of proved parts (the parent's own assumptions remain)</summary>

        - ✅ 1-1-0-5-4-1-1 On a run from power-on with no Start or Select before, a press of Start on the menu's first frame (frame 31) leaves a machine that meets `Press`
        - ✅ 1-1-0-5-4-1-2 On a run from power-on with no Select and no Start on its first frame, the first exit from the title on a frame from 31 to 508 leaves a machine that meets `Press`
        - ✅ 1-1-0-5-4-1-3 On a run from power-on with no Start or Select before the press, a press on a frame from 1657 to 2123, after the first demo, leaves a machine that meets `Press`

        </details>
    - ✅ 1-1-0-5-5 With any input before control, Start on frame 0 included, each end of frame 0 meets the conditions that the frames from control start from
  - 🚨 1-1-0-6 A run outside `Run` does not start 1-2 before frame 1748 either
    - 🚨 1-1-0-6-1 In a run that does not go through the two pipes, 1-2 does not start before frame 1748
    - 🚨 1-1-0-6-2 In a run with a power-up, 1-2 does not start before frame 1748
    - 🚨 1-1-0-6-3 In a run that dies and starts again, 1-2 does not start before frame 1748
    - 🚨 1-1-0-6-4 In a run with the hurry-up music, 1-2 does not start before frame 1748
      <details><summary>11 lines, not pursued further</summary>

      - ✅ 1-1-0-6-4-1 In a run with the hurry-up music that meets `start`, `bLe`, `noStore`, `clean` and `below`, 1-2 does not start before frame 1748
      - 🚨 1-1-0-6-4-2 The first frame that starts the hurry-up music begins as `Start` says, ends with the timer at 100 or less, and leaves the digits of `clock` not above the machine's (assumed: `start`, `bLe`, `noStore`, `clean`, `below`)
        - ✅ 1-1-0-6-4-2-1 A frame that starts in control or in the entrance without the hurry-up music and ends with it ends with the timer at 100 or less, if each instruction meets `CleanM`
        - 🚨 1-1-0-6-4-2-2 The first frame that starts the hurry-up music begins as `Start` says: in the idle loop, in control or in the entrance
          - ✅ 1-1-0-6-4-2-2-1 If frame `b` begins as `Start` says, as frame 1 does, and the frames from `b` meet `noStore` and `clean`, the first frame that starts the music begins as `Start` says
          - 🚨 1-1-0-6-4-2-2-2 Frame `b` begins as `Start` says, each frame from `b` before the music ends with control, and each of their instructions meets `CleanM`
            - ✅ 1-1-0-6-4-2-2-2-1 On a run that meets `ChangesK`, the last frame of either change begins in the idle loop, in the routine of the entrance, with the bytes of `DigitModifier` 0
            - 🚨 1-1-0-6-4-2-2-2-2 Each frame from `b` before the music ends with control, and each instruction of the frames from `b` to the music's frame meets `CleanM`
              - ✅ 1-1-0-6-4-2-2-2-2-1 A frame that starts in control without the hurry-up music, whose instructions meet `CleanM` and do not write the routine, the mode or the task by its address, ends with control
              - 🚨 1-1-0-6-4-2-2-2-2-2 Each instruction of the frames from `b` to the first music frame meets `CleanM`, and on the frames in control before it none writes the routine, the mode or the task by its address (assumed: `noStore`, `clean`)
        - 🚨 1-1-0-6-4-2-3 When the frame after the first music frame begins, the timer digits of `clock` are not above the machine's (assumed: `below`)

      </details>
- 🚨 1-1-a Mario does not enter the vertical pipe of 1-1 before frame 368
  - ✅ 1-1-a-1 If small Mario stands still on the ground at the start of a level, in a land area with nothing around him, the least number of frames to reach the running top speed with a real controller is 34
  - ✅ 1-1-a-2 If small Mario stands still on the ground at the start of a level, in a land area with nothing around him, the least number of frames to reach the running top speed with Left+Right allowed is 32
  - ✅ 1-1-a-3 From the start of 1-1, on open flat ground, Mario moves right at most 2.5·n − 41.94 px in n ≥ 32 frames
  - ✅ 1-1-a-4 Mario enters the vertical pipe exactly when Down is held, he is not rising and both feet are on its top, and he cannot do so before frame 368
  - 🚨 1-1-a-5 On every frame from control to the vertical pipe's entry, the machine follows the model of part a
    - ✅ 1-1-a-5-1 On a real frame whose write of the pipe's routine ends one pass of the foot check, the position when the right foot is read is at or right of the window's left end
    - ✅ 1-1-a-5-2 On a real frame that starts in control, whose instructions meet `Clean` and whose reads of the right foot meet `TilesOK`, the position at the right foot's entry before the routine's write is at or right of the window's left end
      <details><summary>2 lines of children, all ✅</summary>

      - ✅ 1-1-a-5-2-1 The frame that enters the vertical pipe starts in the idle loop in control
      - ✅ 1-1-a-5-2-2 Each instruction of the frame that enters the vertical pipe, up to the write of the pipe's routine, meets `Clean`

      </details>
    - 🚨 1-1-a-5-3 At each read of the right foot on the entering frame, unless Mario is past the pipe's page, the pipe's right tile is in the block buffers only at its place, and only while he is at most one page left of the pipe (assumed: `tiles`)
    - 🚨 1-1-a-5-4 If the first 32 counted frames meet the single-frame conditions of `Real`, each is a step of the opening's model (or frame 32 ends at the level's left end), and frame 32 ends at a position at most `P₀ + 9744`
      - ✅ 1-1-a-5-4-1 Mario does not enter the vertical pipe on any of the first 32 counted frames
      - ✅ 1-1-a-5-4-2 If each of the first 32 counted frames is a step of the opening's model, or frame 32 ends at the level's left end, the position at the end of frame 32 is at most `P₀ + 9744`
      - 🚨 1-1-a-5-4-3 Each of the first 32 counted frames is a step of the opening's model, except that frame 32 may end at the level's left end
        - ✅ 1-1-a-5-4-3-1 On each of the first 32 counted frames, the horizontal state follows `hstep` on the input the player's routine reads, and the position moves by 16·v
        - ✅ 1-1-a-5-4-3-2 The frames left in the air, read from the player's state, change from each of the first 32 counted frames to the next as the opening's model allows
        - 🚨 1-1-a-5-4-3-3 On each of the first 32 counted frames, nothing but Mario's own movement changes the bytes of the opening's model, except the screen's left edge on frame 32, and the position does not wrap below 0 (assumed: `map`, `after`, `afterV`, `page`)
          - ✅ 1-1-a-5-4-3-3-1 None of the first 32 counted frames ends during the movement
          - ✅ 1-1-a-5-4-3-3-2 In the opening's model from the start of 1-1, no input gets Mario left of position 0 in 31 frames
          - ✅ 1-1-a-5-4-3-3-3 If each instruction meets `MapOK`, then on every frame from control to the counted frame 32 the block buffers are those at control, the jumpspring byte is 0 and the player's state is 0, 1 or 2
          - 🚨 1-1-a-5-4-3-3-4 On each of the first 32 counted frames, the vertical bytes after the collision routine are those of the frame's end, and so are the horizontal bytes after the scroll handler, with no collision, unless frame 32 ends at the level's left end (assumed: `after`, `afterV`)
          - ✅ 1-1-a-5-4-3-3-5 A frame that starts in control and ends in control has no instruction that writes the routine, the mode or the task by its address
        - ✅ 1-1-a-5-4-3-4 On the first 32 counted frames, Mario on the ground is at the ground's height, and a jump from it lands at that height between the two lengths of its takeoff speed
          <details><summary>1 lines of children, all ✅</summary>

          - ✅ 1-1-a-5-4-3-4-1 A counted frame of the opening that begins on the ground at the ground's height and reads no jump is followed by one that begins on the ground at the ground's height

          </details>
    - 🚨 1-1-a-5-5 When the frames from control to the pipe entry are read from the real machines, they follow each other and their speed is at most the running top speed (assumed: `own`, `lags`)
      - ✅ 1-1-a-5-5-1 Each frame from control to the pipe entry begins where the frame before ends, with a speed at most the running top speed
      - ✅ 1-1-a-5-5-2 Mario's speed at control is 0
      - 🚨 1-1-a-5-5-3 Each frame not counted from control to the pipe entry keeps the speed, the subspeed, the position, the routine, the mode and the task (assumed: `lags`)
        - ✅ 1-1-a-5-5-3-1 A frame that starts in the idle loop in control, whose instructions meet `Clean` and that does not call the mode's routine keeps the speed, the subspeed, the position, the routine, the mode and the task
        - 🚨 1-1-a-5-5-3-2 Every frame from control to the vertical pipe's entry, counted or not, starts in the idle loop in control, and its instructions before the call meet `Clean`
          - ✅ 1-1-a-5-5-3-2-1 If each counted frame before the entry ends in control and each instruction is `Clean`, every frame from control to the vertical pipe's entry, counted or not, starts in the idle loop in control
          - 🚨 1-1-a-5-5-3-2-2 Each counted frame before the frame that enters the vertical pipe ends in control (assumed: `lags.ctl`)
          - ✅ 1-1-a-5-5-3-2-3 On each frame from control to the entry, no store before the call of the mode's routine touches the speed, the subspeed or the position
        - ✅ 1-1-a-5-5-3-3 A frame not counted from control to the vertical pipe's entry ends paused and does not call the mode's routine
          <details><summary>2 lines of children, all ✅</summary>

          - ✅ 1-1-a-5-5-3-3-1 A frame that starts in the idle loop in control, whose instructions meet `Clean` and do not write the pause byte through an index or a pointer, and that ends paused does not call the mode's routine
          - ✅ 1-1-a-5-5-3-3-2 No instruction of a frame not counted from control to the entry writes the pause byte through an index or a pointer

          </details>
    - 🚨 1-1-a-5-6 On the first 32 counted frames no block, hole or wall is near Mario, and he is in the air only during a jump
    - 🚨 1-1-a-5-7 Every jump of part a from the ground lands at the ground's height between the two lengths of its takeoff speed
      <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-a-5-7-1 Every jump of the opening's vertical model from the ground, with A pressed or not on each frame, lands at the ground's height between the two lengths of its takeoff speed
      - ✅ 1-1-a-5-7-2 Each of the first 32 counted frames that is a takeoff or in the air is followed by a counted frame whose vertical bytes are the step of the opening's vertical model

      </details>
    - 🚨 1-1-a-5-8 One frame of the relaxed model keeps the speed within the running top speed and gives V' ≤ max(V, 0) + a_max, with V = 256·speed + subspeed and a_max the largest friction adder (assumed: `GainBound`)
    - 🚨 1-1-a-5-9 On the frame that enters the vertical pipe, `P₂` is the position at the end of the move, and it is at or right of the window's left end (assumed: `edge`, `moved`)
      - ✅ 1-1-a-5-9-1 On the entering frame, if up to the write the position is not stored at the screen's edge and the head bumps no block, the position does not change from the end of the move to the foot check
      - 🚨 1-1-a-5-9-2 On the frame that enters the vertical pipe, up to the write the position is not stored at the screen's edge and Mario's head bumps no block (assumed: `edge`)
      - 🚨 1-1-a-5-9-3 On the frame that enters the vertical pipe, `P₂` is the position at the end of the move (assumed: `moved`)
    - 🚨 1-1-a-5-10 Each instruction of the frames from control to the vertical pipe's entry meets `CleanK` of the union of the four guards (assumed: `chg.upCleanU`)
- 🚨 1-1-b Control in the bonus room comes at least 91 counted frames after Mario enters the vertical pipe
  - ✅ 1-1-b-1 From the entry states listed on the page, control in the bonus room comes exactly 91 frames after Mario enters the vertical pipe
  - ✅ 1-1-b-2-1 Every machine equal to a machine whose pipe timer has just run out on its registers and similar state and on a list of RAM bytes gets control exactly 43 frames later with no input, whatever its other bytes are
  - ✅ 1-1-b-2-2 If the number of frames left falls by at most one per frame, there is no control on the first 90 frames after the entry, for any inputs
  - ✅ 1-1-b-2-3 A machine that meets the conditions at frame 50 gets control exactly 41 frames later with no input, whatever its other bytes are
  - 🚨 1-1-b-3 From the vertical pipe's entry to control in the room, each machine of the run is one of the states that part b lists for the pipe's frames
    - ✅ 1-1-b-3-1 A run whose machines meet `chg` satisfies `change₁`: control in the room comes at least 91 counted frames after the vertical pipe's entry
    - ✅ 1-1-b-3-2 A run that meets a condition on the state at the entry, conditions at some places of the pipe's frames and a condition at the exit, with no Start on the frames of the game core after the pipe, takes at least 91 counted frames from the entry to control
    - ✅ 1-1-b-3-3 In the change into the room, a frame that ends with the game paused takes nothing off the frames left
    - 🚨 1-1-b-3-4 At the vertical pipe's entry the machine is in the idle loop, the pipe's timer is at least 48, and the 109 bytes of `Entry` match the reference entry
      - ✅ 1-1-b-3-4-1 If Start is pressed on the title as `TitleStart` says and each instruction from control to the entry is `Clean`, at the vertical pipe's entry the machine is in the idle loop, the pipe's timer is at least 48 and 74 bytes of `Entry` match the reference entry
      - 🚨 1-1-b-3-4-2 At the vertical pipe's entry the 35 bytes of `Entry` that do not come from the frames in control match the reference entry (assumed: `chg.entryRest₁`)
        <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

        - ✅ 1-1-b-3-4-2-1 The change into the room takes at least 91 counted frames whatever the values at the entry of 19 bytes that the pipe's frames do not use
        - ✅ 1-1-b-3-4-2-2 The change into the room takes at least 91 counted frames whatever the first square channel's effect queue is at the entry

        </details>
      - ✅ 1-1-b-3-4-3 Each frame from control to the vertical pipe's entry starts in the idle loop in control
      - ✅ 1-1-b-3-4-4 Each instruction of the frames from control to the vertical pipe's entry is `Clean` for the guard of the entry's state
      - ✅ 1-1-b-3-4-5 The level's number at the vertical pipe's entry is that of the reference entry
    - 🚨 1-1-b-3-5 On the vertical pipe's frames, at each place of the table, the dot is under its bound and the machine is in a row of that place (assumed: `chg.places₁`)
    - 🚨 1-1-b-3-6 No frame of the game core from the vertical pipe's entry to control in the room has Start in its input (assumed: `chg.noStart₁`)
    - 🚨 1-1-b-3-7 At the vertical pipe's exit the pause sound's queue is as at the reference, so are the two effects and the song's row when it is silent, and the screen buffer has a form of the table (assumed: `chg.quiet₁`)
      <details><summary>3 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-b-3-7-1 With rows that carry the sound's bytes in tables, the change into the room needs at the exit only that the pause sound is silent with the song in a row or the unpause sound plays, and that the game timer is not 000
      - ✅ 1-1-b-3-7-2 If the pause at the vertical pipe's entry is in a class that is not paused, then on the pipe's frames, for any input, it stays in one of 88 classes, and at the exit the pause sound is silent, or the unpause sound plays, or the unpause was pressed on that frame
      - ✅ 1-1-b-3-7-3 If Start is pressed on the title as `TitleStart` says and every instruction from control to the entry is `Clean`, then at the entry the pause is silent, or the unpause sound plays, or the unpause was pressed on that frame

      </details>
    - 🚨 1-1-b-3-8 Each `lag` frame of the change into the room ends with the game paused (assumed: `chg.paused₁`)
    - 🚨 1-1-b-3-9 The game timer is not 000 at the vertical pipe's entry nor at its exit, and the frames left are not 0 before control in the room (assumed: `chg.time₁`)
      - ✅ 1-1-b-3-9-1 The vertical pipe's frames do not store to the game timer's digits, so a timer that is not 000 at the entry is not 000 at the exit
      - 🚨 1-1-b-3-9-2 On a run from control, the game timer is not 000 at a vertical pipe's entry that meets `Rest`
    - ✅ 1-1-b-3-10 At the room's first control bits 0 to 6 of the pause byte are 0
  - 🚨 1-1-b-4 From every entry of a real run, with any input but Start and Select, control in the bonus room comes exactly 91 frames after Mario enters the vertical pipe
    - 🚨 1-1-b-4-1 In the change into the room, two states reached from the entry after the same number of frames that differ only in the bytes echoing the buttons still differ only there after the same input (assumed: `Merge`)
    - 🚨 1-1-b-4-2 At frame 50 of the change into the room of every run, Mario's size is 0 or 1, the game timer is not 000 and 220 listed bytes have the reference's values (assumed: `Cond`)
    - 🚨 1-1-b-4-3 On a real run, six objects do not gather close together during the change into the room
- 🚨 1-1-c Mario enters the side pipe at least 111 frames after the first control in the bonus room (459 → 570 in the TAS)
  - ✅ 1-1-c-1 Moving slower than 1.5625 px/frame, Mario moves at most 1.5·K px plus a bound that depends only on n in K air frames and the n frames after them
  - ✅ 1-1-c-2 Over all takeoff speeds and ways of pressing A, the frames on which Mario rises at the height of a direct grab of the flagpole, the earliest frame he can land on a block and the earliest frame he can fall to the ground are those in the page's table
  - ✅ 1-1-c-3 With control in the bonus room at frame 459, over all inputs, Mario jumping from the floor at 1.5625 px/frame or more and staying left of the brick block's corner while his feet are low does not reach the block's right end at frame 557
  - ✅ 1-1-c-4 Mario enters the side pipe ⇔ he is not rising ∧ his feet are in the landing depth of the ground ∧ he faces right ∧ his right side is in the pipe's mouth
  - ✅ 1-1-c-5 In every run that has the fields of `RoomRun`, the frame `E` Mario enters the side pipe is at least `C + 111`, with `C` the first control in the bonus room
  - ✅ 1-1-c-6 `E ≥ C + 111` also holds for runs that stand on the left wall, jump and reach the block without touching the floor
  - 🚨 1-1-c-7 The real frames of every run from the first control in the room to the side pipe's entry have the fields of `RoomRun`
    - ✅ 1-1-c-7-1 If `t₀ < C + 111`, under `clean` each frame of the room up to `t₀` follows `hstep` or leaves him stopped, and moves at most the top speed
      <details><summary>4 lines of children, all ✅</summary>

      - ✅ 1-1-c-7-1-1 On each frame of the room up to `t₀` nothing writes the horizontal bytes before the player's routine, the frame does not end during the movement, and, if `t₀ < C + 111`, `P + 2048 < 2²⁴`
      - ✅ 1-1-c-7-1-2 In each frame of the room before the entry, the machine at the player's routine is in the state `AtV`, and a frame that ends not paused comes there
      - ✅ 1-1-c-7-1-3 Under `farNear` on the frames before `C + 111` (a frame that starts between 8 px and 11.5 px ends at 8 px or more), when `t₀ < C + 111` each frame of the room up to `t₀` starts at 8 px or more
      - ✅ 1-1-c-7-1-4 Under `roomLag` (in the room a frame that ends paused is a `lag` frame), each frame that ends paused between the room's frames keeps what the model reads

      </details>
    - ✅ 1-1-c-7-2 Under the conditions of the change into the room, if `left₁` is not 0 before control, the machine at the first control in the room is stopped, faces right, falls from the start's height at the start position, and has stored speed 0
    - ✅ 1-1-c-7-3 On a real frame whose routine write ends one pass of the side check, the position when the page is read is at or right of the mouth's left end
    - 🚨 1-1-c-7-4 A frame of the room that does not follow `hstep` stops him at the left wall before `C + 37`, is at the wall or no more than one top-speed frame left of the corner up to `C + 41`, and, if `t₀ < C + 111`, ends with `RunningSpeed` 0 (assumed: `wall`, `late`, `ab_run`)
      <details><summary>4 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-4-1 The theorem asks `stop_run` only from `C + 34` on frames that start with `RunningSpeed` 0, and `late` only after an earlier wall hit
      - ✅ 1-1-c-7-4-2 A frame of the room that comes to the player's routine with `RunningSpeed` 0, in the air or on the ground with the stored speed below the running threshold or a new press of A, ends with `RunningSpeed` 0
      - ✅ 1-1-c-7-4-3 If `t₀ < C + 111`, when a frame of the room stops him and comes to its player's routine with the stored speed `|v|` and the side not masked, the next frame reads the size of `hstep`'s speed from the state before
      - ✅ 1-1-c-7-4-4 If `t₀ < C + 111`, after a frame of the room that follows the model the stored speed is `|v|`, and after a stop that comes with a stale stored speed it is at most one adder and a fraction unless he is in the air with neither Left nor Right

      </details>
    - 🚨 1-1-c-7-5 If `t₀ < C + 111`, in the room his height follows the first fall, the floor and `vstep`, before `C + 51` he stands off the floor only on a frame that a side stops, whose input is read at the player's routine, and his low frames are at most `lowB` past the corner (assumed: `stand_wall`, `read_stop`)
      <details><summary>22 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-5-1 On the first 8 frames of a jump from the floor in the room, the vertical state at the end of each frame is that of `vstep`
      - ✅ 1-1-c-7-5-2 At the end of each frame of the room before the entry, in a jump the halt value is 1 and bit 7 of A of the frame before is bit 7 of A
      - ✅ 1-1-c-7-5-3 A frame of the room before `t₀` that goes from the air to standing ends on a whole row with vertical speed 0
      - ✅ 1-1-c-7-5-4 If `t₀ < C + 111`, up to the first stand in the room the vertical state is one of the first fall from the state at first control, so before `C + 34` he is not on the floor, a frame with no jump is `VDrop`, and with no wall a stand at `C + 34` is on the floor
      - ✅ 1-1-c-7-5-5 A frame of the room that starts standing with no new press of A keeps the height and the speed or lands, so, if `t₀ < C + 111`, with no jump since first control a frame with no jump is `VDrop` and before `C + 34` he is not on the floor
      - ✅ 1-1-c-7-5-6 A frame of the room that starts standing with a new press of A ends on the takeoff of its height and stored speed, so, if `t₀ < C + 111`, with the first stand at `C + 15` or later he is not on the floor before `C + 34` whatever the input
      - ✅ 1-1-c-7-5-7 The column routine makes, for every stack byte, the pointer of the column and buffer that each of the 32 selectors names
      - ✅ 1-1-c-7-5-8 The player's collision routine reads the tile selected by its entry position and the ROM's offsets and returns to its caller
      - ✅ 1-1-c-7-5-9 If `t₀ < C + 111`, on a run with no wall the state before the landing is in the fall's layer, and the vertical step of the landing frame is the move's or the landing
      - ✅ 1-1-c-7-5-10 Under a local check of the instructions from a cut, a real foot call of the room enters with the cut's coordinates and the foot's index and returns the map byte of that cell
      - ✅ 1-1-c-7-5-11 A foot cut built from the values at the end of the move Q passes both foot checks at the 80 horizontal positions of a reference set, the six control bytes at `PlayerSubs` of a room frame are known, and after the right foot returns the caller writes the standing state under a local condition
      - ✅ 1-1-c-7-5-12 If `t₀ < C + 111`, in a run with no wall he stands on the floor at the end of frame `C + 34`, the last frame of the first fall
      - ✅ 1-1-c-7-5-13 At the end of the move of the landing frame of the first fall, the collision-disable flag is 0, and, if `t₀ < C + 111`, the vertical page is 1
      - ✅ 1-1-c-7-5-14 If `t₀ < C + 111`, in a run with no wall each frame from `C + 34` to `C + 49` that starts on the floor, when he has stood on the floor since the end of the fall, stays on the floor with a ground input or takes off with a jump input to a first state of a jump from the floor
      - ✅ 1-1-c-7-5-15 A frame of the room whose end of the move has the vertical page 1, the page 0, x below 16, a height from 32 to 206, the state 0, 1 or 2, a vertical speed that is not negative and a speed 0 or negative but not −128, and that ends in the player's routine, does not end standing away from the floor with a speed other than 0
      - ✅ 1-1-c-7-5-16 If `t₀ < C + 111`, a frame of the room before `C + 34` that ends standing away from the floor, with no earlier frame in the state 0, does not follow `hstep`
      - ✅ 1-1-c-7-5-17 If `t₀ < C + 111`, with no wall hit, a frame from `C + 37` to `C + 43` that ends on the floor, on the floor since the end of the fall, is `LowAt`
      - ✅ 1-1-c-7-5-18 If `t₀ < C + 111`, with no wall hit, a frame of a jump from the floor up to `C + 43` that ends at the height 152 px or below is `LowAt`
      - ✅ 1-1-c-7-5-19 If `t₀ < C + 111`, with no wall hit, a jump frame by `C + 43` that ends from 136 to 151 px past the corner after a frame left of the corner is at most one frame at the top speed past it
      - ✅ 1-1-c-7-5-20 If `t₀ < C + 111`, up to `C + 43` frame `C + j` is at most `lowB(j)` (one frame at the top speed past the corner for each frame after `C + 36`, or after `C + 40`), except a frame from 136 to 151 px when every frame from `C + 40` on is at or past the corner
      - ✅ 1-1-c-7-5-21 If `t₀ < C + 111`, with no wall hit, a jump frame from `C + 41` to `C + 43` that ends from 136 to 151 px, when every frame from `C + 40` on is at or past the corner, is at most `lowB` of its frame
      - ✅ 1-1-c-7-5-22 From `C + 34` on, the theorem asks `stand_wall` only for a stand with no jump since an earlier frame in the state 0

      </details>
    - 🚨 1-1-c-7-6 If `t₀ < C + 111`, a frame of the room before `C + 37` that does not follow the model reads a stored speed below the air threshold (assumed: `ab_early`)
      <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-6-1 The theorem uses the stored speed read before `C + 37` only from the end of the fall on
      - ✅ 1-1-c-7-6-2 If `t₀ < C + 111`, up to the end of the fall the stored speed is below the air threshold unless an earlier frame came with the side masked

      </details>
    - 🚨 1-1-c-7-7 In a run with no wall hit and no stop, the last takeoff before `t₀` is from the floor and reads the stored speed, and its jump follows `vstep` in the air to a landing on the block with `LowAt` on its low frames (assumed: `Approach`)
    - 🚨 1-1-c-7-8 If `t₀ < C + 111`, Mario gets past the block's right end by stepping off or jumping from its top, and enters the side pipe at least 12 frames after that (assumed: `sideStep` and `topStep` on the frames before `C + 111` that begin and end with the vertical page 1 at most at the floor's height and begin at most 2.5 px left of the block's left column or right of it, `fastTake` at the takeoffs from 112 and 144 px before `C + 111` after a stand that ends with a speed of size at least `A`, `highLand` on the frames before `C + 111`, and `standLow` on the frames before `C + 67`)
      <details><summary>15 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-8-1 Every measured run that gets past the block's right end before the entry steps off the block's top or jumps from it, and is on the floor by the entering frame
      - ✅ 1-1-c-7-8-2 If `t₀ < C + 111`, the entry comes at least 12 frames after `t₀`, the first frame past the block's right end
      - ✅ 1-1-c-7-8-3 In the air the movement routine keeps the fall force, the jump's origin and the state, and a fall reads neither the jump force nor the origin
      - ✅ 1-1-c-7-8-4 If `t0 < C + 111`, the entry comes at least 12 frames after `t0` when a landing past the block's right end may be at any height
      - ✅ 1-1-c-7-8-5 The frame before the entry into the side pipe ends standing on the floor, or in the air one frame of the jump above the floor's height
      - ✅ 1-1-c-7-8-6 In the air below the air threshold a frame keeps the speed and the stored speed at most `A − 1`, and the speed after its end of the move stays or is 0
      - ✅ 1-1-c-7-8-7 A room frame where the clamp at the screen's edge chooses nothing at the end of the move ends at most one pixel from the position there, and one pixel forward only from a speed at most 0
      - ✅ 1-1-c-7-8-8 If `t₀ < C + 111`, on each frame of a slow jump from the block's top that starts left of the block's right end, until it reaches the floor, the clamp at the screen's edge chooses nothing at the end of the move
      - ✅ 1-1-c-7-8-9 If `t₀ < C + 111`, from a stand on the block's top, or a state of a jump from it above the top, at the end of frame `t₀ − 1`, the entry comes at least 12 frames after `t₀`
      - ✅ 1-1-c-7-8-10 If `t₀ < C + 111` and every frame before `t₀` that is neither in the air above the block's top nor standing at its height ends left of the block's left column, no frame ends below the floor's height, no stand is more than one row above the top, and a jump from 112 or 144 px moves at most 1.5 px a frame, then at the end of frame `t₀ − 1` he stands on the block's top or is in a jump from it above the top
      - ✅ 1-1-c-7-8-11 If `t₀ < C + 111` and every takeoff from 112 or 144 px that reads a stored speed at or above `A` ends with the speed and the stored speed below `A`, every jump from such a height moves at most 1.5 px a frame to the right before `t₀`
      - ✅ 1-1-c-7-8-12 If `t₀ < C + 111`, no stand before `C + 67` is more than one row above the block's top, every such stand before `C + 111` is left of the block's left column, and no frame before `C + 111` from the air at most at the floor's height that ends in the air falling ends below it, then no stand before `t₀` is more than one row above the top and no frame before `t₀` ends below the floor's height
      - ✅ 1-1-c-7-8-13 If `t₀ < C + 111`, no stand before `C + 67` is more than one row above the block's top, and every landing from the air before `C + 111` at 16 px or lower that high ends left of the block's left column, then every frame before `t₀` ends at most at the floor's height with the vertical page 1, and no stand before `t₀` is that high
      - ✅ 1-1-c-7-8-14 If `t₀ < C + 111`, no stand before `C + 67` is more than one row above the block's top, every landing from the air before `C + 111` at 16 px or lower that high ends left of the block's left column, each low frame before `t₀` that begins and ends with the vertical page 1 at most at the floor's height, from a low frame left of the block's left column, from above the top or from a stand at its height, ends left of the block's left column, and each takeoff from 112 or 144 px that reads a stored speed at or above `A` ends with the speed and the stored speed below `A`, then at the end of frame `t₀ − 1` he stands on the block's top or is in a jump from it above the top
      - ✅ 1-1-c-7-8-15 If `t₀ < C + 111`, no stand before `C + 67` is more than one row above the block's top, every landing from the air before `C + 111` at 16 px or lower that high ends left of the block's left column, each low frame before `t₀` that begins and ends with the vertical page 1 at most at the floor's height and begins at most 2.5 px left of the block's left column or right of it, from a low frame left of the block's left column, from above the top or from a stand at its height, ends left of the block's left column, and each takeoff from 112 or 144 px after a stand that ends with a speed of size at least `A`, that reads a stored speed at or above `A`, ends with the speed and the stored speed below `A` or with the speed 0, then at the end of frame `t₀ − 1` he stands on the block's top or is in a jump from it above the top

      </details>
    - 🚨 1-1-c-7-9 A jump over the whole block takes off not far past the corner and follows `vstep` in the air; a slow one reads a stored speed below the threshold, and a fast one takes off from the floor and stays near the corner while his feet are low (assumed: `Over`)
    - ✅ 1-1-c-7-10 No frame of the room before the entry comes to either of the two places where the head's collision changes his vertical motion
    - 🚨 1-1-c-7-11 In the room the vertical motion of a jump depends on the horizontal motion only through the speed at its takeoff
      <details><summary>1 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-11-1 Each frame of the room before the entering frame that starts in the air ends with the vertical bytes of `vstep`, or with their landing when `vstep` falls

      </details>
    - 🚨 1-1-c-7-12 On every frame of the room up to the entry the block buffers hold the map's values except for coins taken, and the corner, the goal, the floor and the left wall of the other fields are the map's
      <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-12-1 On every frame from the first control in the room to the side pipe's entry, every byte of the block buffers that is not a coin in the map has the map's value
      - ✅ 1-1-c-7-12-2 At every instruction inside a frame of the room the non-coin map bytes stay, and a real player collision call returns them

      </details>
    - 🚨 1-1-c-7-13 If `t₀ < C + 111`, before `C + 34` an air or jump frame keeps his facing, and he stands during the fall only after a frame that moves left at `standV` or more, more than one pixel left of the corner (assumed: `stand_fast`)
      <details><summary>4 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-13-1 Before `C + 34`, a frame with an air or a jump input that follows `hstep` keeps the facing
      - ✅ 1-1-c-7-13-2 If `t₀ < C + 111`, before `C + 34` a frame with an air or a jump input keeps the facing
      - ✅ 1-1-c-7-13-3 The theorem needs the position before a stand of the fall only on the frame before the first stand
      - ✅ 1-1-c-7-13-4 If `t₀ < C + 111`, before the first stand of the fall he is more than one pixel left of the corner, and a stand needs x at most 12 at the end of the move

      </details>
    - 🚨 1-1-c-7-14 No run jumps from the left wall and passes over the block with no landing on it (assumed: `way`)
      <details><summary>3 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-c-7-14-1 With no wall hit and no stop, a landing on the block puts `t₀` after `C + 98` also when a big player's last low frame is past the corner, except after a slow takeoff on `C + 35`
      - ✅ 1-1-c-7-14-2 With no wall hit and no stop, a big player whose last low frame is past the corner and who takes off slowly on `C + 35` gets past the block's right end only after `C + 98`
      - ✅ 1-1-c-7-14-3 If `t₀ < C + 111`, with no wall hit and no stop, every low frame of the last takeoff that is left of the corner, or that is by `C + 43` on a jump by `C + 40` that ends at 152 px or below, is `LowAt`

      </details>
    - ✅ 1-1-c-7-15 The room's machine at its first control is the run's real machine at `b₁`, the first control after the change into the room
    - ✅ 1-1-c-7-16 On a real frame in the room that enters the side pipe, the position at the end of the move before the write is at or right of the mouth's left end
    - ✅ 1-1-c-7-17 At every read of the block buffer routine on the entering frame `E`, the side pipe's two tiles are only in the pipe's column
    - ✅ 1-1-c-7-18 `P(E)`, the position at the end of the entering frame, is at or right of the mouth's left end
      <details><summary>2 lines of children, all ✅</summary>

      - ✅ 1-1-c-7-18-1 Up to the write on the entering frame the head hits no block, and left of the mouth the store at the screen's edge writes the position that is already there
      - ✅ 1-1-c-7-18-2 On a frame of the room that writes the side pipe's routine, the position at the frame's end is at or right of the mouth's left end

      </details>
- 🚨 1-1-d Control above ground comes at least 282 counted frames after Mario enters the side pipe, `E_b + 282 ≤ C_s` (570 → 852 on the TAS)
  - ✅ 1-1-d-1 From each entry state listed on the page, with no input, control above ground comes exactly 282 frames after Mario enters the side pipe
  - ✅ 1-1-d-2-1 A machine that agrees with the state where the side pipe's timer has run out on its registers and on a list of RAM bytes gets control exactly 122 frames later with no input
  - ✅ 1-1-d-2-2 A machine that meets `EntryCond` at the side pipe's entry has no control on the first 160 frames, for any inputs
  - ✅ 1-1-d-2-3 A machine that meets `ExitCond` at the side pipe's exit has no control on the next 121 frames, for any inputs with no Start on the frames of the game core
  - 🚨 1-1-d-2-4 From the first control in the room to the side pipe's entry the screen stays on the first page, the entry has the long timer, and if 16 bytes at the entry are as in a reference, the entry meets `Entry2`
    - ✅ 1-1-d-2-4-1 Under the conditions of the change into the room, if the time is not up at its exit and `b₁` is the first control, the state at the first control in the room meets `Room`
    - 🚨 1-1-d-2-4-2 Each instruction of each frame of the room, from the first control to the side pipe's entry, meets `SiteOK` (assumed: `roomLateU`, `roomReads`, `roomRead`, `roomOff₆`; `roomRead` and this statement's head clause are false on some real runs of a small player, pages 1-1-d-2-4-2-10 and 1-1-d-2-4-2-19)
      <details><summary>19 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-d-2-4-2-1 Of the six parts of `SiteOK` in the room, `Off` holds on the frames that start with the control of the screen's buffers at 0, and `Reads` at every read through a pointer but the screen update's
      - ✅ 1-1-d-2-4-2-2 On a frame of the room after one that starts with the screen buffers' control at 0, the screen update's reads through its pointer read RAM and the first buffer's offset is below 64 where used
      - ✅ 1-1-d-2-4-2-3 On a frame of the room that starts in a class of the screen buffers' records, every instruction away from the idle loop runs 6000 dots or more before the frame's end if the sound routine's instructions run by dot 9,000 and the reads for the head are in free cells of the map
      - ✅ 1-1-d-2-4-2-4 On every frame of the room every instruction away from the idle loop runs 6000 dots or more before the frame's end if, on a chain's fourth frame and later and on the frame after a chain of four or more frames, the back jumps of the screen update's loop run by dot 7,500 and its reads through its pointer read RAM, on a chain's third frame at the instructions where the control is 6 and on every later frame of a chain the first buffer's offset is below 64 where used, and the reads for the head are in free cells of the map
      - ✅ 1-1-d-2-4-2-5 On every frame of the room a coin's erase through a pointer into the first block buffer writes in the block buffers
      - ✅ 1-1-d-2-4-2-6 On every frame of the room the coin's erase writes in the block buffers
      - ✅ 1-1-d-2-4-2-7 On every frame of the room the player's height and the erase's row stay in ranges that keep the coin's erase inside the block buffers
      - ✅ 1-1-d-2-4-2-8 On every frame of the room the block buffer routine reads 0 or a tile of the reference's block buffers
      - ✅ 1-1-d-2-4-2-9 Before the entering frame no frame of the room reads the position in the side pipe's code
      - ✅ 1-1-d-2-4-2-10 On every frame of the room a read for the head gives the empty tile or a coin when the cell it reads is free in the map
      - ✅ 1-1-d-2-4-2-11 On a frame of the room whose head reads are in free cells of the map, the position's low bits are not 0 where the side pipe's code reads it
      - ✅ 1-1-d-2-4-2-12 On every frame of the room that starts in a class of the screen buffers' records and whose reads for the head are in free cells of the map, every instruction away from the idle loop runs 6000 dots or more before the frame's end
      - ✅ 1-1-d-2-4-2-13 On the room's first frame and on every frame of the room after a frame from control 6, if the back jumps of the screen update's loop run by dot 7,500, the screen update's reads through its pointer read RAM, on a frame from control 6 after a frame from control 6 the first buffer's offset is below 64 where used, and the reads for the head are in free cells of the map, every instruction away from the idle loop runs 6000 dots or more before the frame's end
      - ✅ 1-1-d-2-4-2-14 On a frame of the room after a frame from control 6 that came after a frame from control 0, if the reads for the head are in free cells of the map and, when the frame starts from control 6 with the first buffer's offset 43 or more, that offset is below 64 where used, then the screen update's reads through its pointer read RAM, every instruction away from the idle loop runs 6000 dots or more before the frame's end, and if the frame starts from control 6 with the first buffer's offset below 43, the offset is below 64 where used
      - ✅ 1-1-d-2-4-2-15 On a chain's second frame, if the reads for the head are in free cells of the map, the screen update's reads through its pointer read RAM, the first buffer's offset is below 64 where used, every instruction away from the idle loop runs 6000 dots or more before the frame's end, and the frame ends in a class of the records that the walks know
      - ✅ 1-1-d-2-4-2-16 On a chain's third frame, if the reads for the head are in free cells of the map and the first buffer's offset is below 64 where used at the instructions where the control is 6, the screen update's reads through its pointer read RAM, the offset is below 64 where used, and every instruction away from the idle loop runs 6000 dots or more before the frame's end
      - ✅ 1-1-d-2-4-2-17 On a chain's third frame, if the reads for the head are in free cells of the map and the first buffer's offset is below 64 where used at the instructions where the control is 6, the frame ends with the control at 0 in a class of the records that the walks know, or with the control at 6, or in another routine
      - ✅ 1-1-d-2-4-2-18 Every state with control in the rows of the time of the first change knows the control of the screen's buffers at 0 and a pattern of the records that the walks know
      - ✅ 1-1-d-2-4-2-19 If each instruction of the room's frames meets `SiteOK` with no head clause and none is at the head check's test of the solid tiles, every frame of the room starts in the room's condition with the map, every instruction is clean and is neither at the head's routine nor at the bump, and at the side pipe's entry the timer is the long one and the page and the lock are the reference's

      </details>
    - ✅ 1-1-d-2-4-3 Each frame from the first control in the room up to the side pipe's entry starts in the player's routine
  - 🚨 1-1-d-2-5 At the side pipe's entry the 16 bytes of `EntryRest` are as in a reference (assumed: `chg.entry₂`)
    <details><summary>13 lines of proved parts (the parent's own assumptions remain)</summary>

    - ✅ 1-1-d-2-5-1 At the side pipe's entry, if the area music's buffer has the reference's value, so do the song's pointer, square 1's offset, the event music's buffer and the noise effect's buffer
    - ✅ 1-1-d-2-5-2 At the side pipe's entry the routine byte is the side pipe's
    - ✅ 1-1-d-2-5-3 The level's number at the side pipe's entry is that of the vertical pipe's entry
    - ✅ 1-1-d-2-5-4 At the side pipe's entry the player's height is that of the reference entry, whether he is small or big
      - ✅ 1-1-d-2-5-4-1 A read nearer to the side pipe's mouth than the coins' gap returns no coin, and the non-coin map byte at a head read is in `SiteOK`'s head class
      - ✅ 1-1-d-2-5-4-2 If a big player's first upper side read at 192 px finds the side pipe, the head read at the same horizontal position within the landing band cannot meet both `SiteOK` and `Solid`
      - ✅ 1-1-d-2-5-4-3 A frame of the room that starts with a big player and ends with the side pipe's routine ends with the height of the reference entry
      - ✅ 1-1-d-2-5-4-4 The frame that enters the side pipe starts with a small or a big player
    - ✅ 1-1-d-2-5-5 At the side pipe's entry the first screen buffer's offset and four of its bytes are those of a reference of the entry
      - ✅ 1-1-d-2-5-5-1 Every frame of the room starts with the control of the screen's buffers at 0 or 6
      - ✅ 1-1-d-2-5-5-2 A frame of the room that starts with the control of the screen's buffers at 6, on page 0, at 16 to 180 px does not enter the side pipe
      - ✅ 1-1-d-2-5-5-3 A frame of the room that starts with the control of the screen's buffers at 0 or 6 and ends with it at 6 ends with the position from 16 to 180 px
      - ✅ 1-1-d-2-5-5-4 A frame of the room that starts with the control of the screen's buffers at 0 or 6 and ends with it at 6 ends on page 0 at 16 to 180 px, whatever the page at its start

    </details>
  - 🚨 1-1-d-3 On the change out of the side pipe every `lag` frame ends paused, no Start is pressed after the pipe, the exit meets `QuietK`, and the game timer is not 000
    - ✅ 1-1-d-3-1 `chg` implies `change₂`, that is `E_b + 282 ≤ C_s`
    - 🚨 1-1-d-3-2 Each `lag` frame of the change out of the side pipe ends paused and does not lower `left` (assumed: `chg.paused₂`)
    - 🚨 1-1-d-3-3 No input has Start on the frames of the game core after the side pipe, up to control above ground (assumed: `chg.noStart₂`)
    - ✅ 1-1-d-3-4 Bits 1–6 of the pause byte are 0 at the room's first control, the side pipe's entry meets `PauseE`, and its exit meets `QuietK`
      <details><summary>4 lines of children, all ✅</summary>

      - ✅ 1-1-d-3-4-1 One step of the CPU changes RAM only at the address its instruction stores to and at the stack bytes it pushes
      - ✅ 1-1-d-3-4-2 If at the side pipe's exit `QuietK` holds and the game timer is not 000, then for any inputs with no Start on the frames of the game core the machine stays in rows that forget the sound's bytes up to control
      - ✅ 1-1-d-3-4-3 If the side pipe's entry meets `PauseE`, then on the pipe's frames for any input the pause stays in one of 90 classes, and the exit meets `QuietK`
      - ✅ 1-1-d-3-4-4 If bits 1 to 6 of the pause byte are 0 at the room's first control, then at the side pipe's entry the pause is silent, plays the unpause sound with the pause timer one more than its counter, or was just unpaused (`PauseE`)

      </details>
    - 🚨 1-1-d-3-5 The game timer is not 000 at the side pipe's entry, and `left` is not 0 on any frame from the entry until control above ground (assumed: `chg.time₂`)
      <details><summary>1 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-d-3-5-1 The side pipe's frames do not store to the game timer's digits, so a timer that is not 000 at the entry is not 000 at the exit

      </details>
  - 🚨 1-1-d-4 Every real entry into the side pipe gets control above ground exactly 282 frames later, for every input without Start and Select
    - 🚨 1-1-d-4-1 Two states reached from the entry after the same number of frames with equal keys go on to equal keys under the same input (assumed: `GMerge`)
    - 🚨 1-1-d-4-2 When the side pipe's timer has run out, the 43 bytes of `Rfix` have the values of the reference `T` (assumed: `H3`)
    - 🚨 1-1-d-4-3 At every real entry into the side pipe, `x` at the end of the entering frame is not a multiple of 16
    - 🚨 1-1-d-4-4 No real run has six objects close together during the change out of the side pipe
- 🚨 1-1-e From control above ground at frame 852, on every input Mario does not reach the pole's range by frame 1085
  - ✅ 1-1-e-1 If the frames from control at 852 follow `hstep` up to a first hit after frame 8 and are `TopSpeed.Frame`s, Mario does not reach the pole's range by frame 1085
  - 🚨 1-1-e-2 The real frames from control above ground follow the model of 1-1-e-1: stopped at control, `hstep` up to the first hit, no hit on frames 1 to 8, each frame a `TopSpeed.Frame`
    - ✅ 1-1-e-2-1 At control above ground Mario is stopped, with the horizontal state and the position of the machine at control `B.m`
    - ✅ 1-1-e-2-2 Before the first hit every frame from control follows `hstep`, and his position is at most that of the model on the inputs the player's routine reads
    - ✅ 1-1-e-2-3 The frame of the first hit ends with his speed at most 0
    - ✅ 1-1-e-2-4 On frames 1 to 8 Mario stays in the box where the collision routine finds no side hit, so the first hit is not before frame 9
    - ✅ 1-1-e-2-5 Each frame from a clean state follows `hstep` and ends in a clean state, or it is a hit
    - ✅ 1-1-e-2-6 Each frame read from the machines starts where the frame before it ends
    - ✅ 1-1-e-2-7 The bounds of `TopSpeed.Frame` and `Hit` hold with a stop at the screen's left edge, which ends with speed at most 0 and at most 1 px past the larger of the start and the edge
    - 🚨 1-1-e-2-8 Each frame from a clean state is a `OneFrame`: it follows `hstep` and one outcome of the collision routine, or it is a hit
      - ✅ 1-1-e-2-8-1 From the player's routine to the scroll handler the horizontal state follows `hstep` and the position moves by 16·v₂
      - 🚨 1-1-e-2-8-2 Outside the movement, each frame from a clean state changes the horizontal state, the position and the collision bits only as `OneFrame` allows
        - ✅ 1-1-e-2-8-2-1 Each frame comes to the player's routine with the horizontal bytes and the collision bits of its start, in the state `AtCtrl0` that the movement needs
        - 🚨 1-1-e-2-8-2-2 Each frame's two ends and its part after the scroll handler are as the movement and `OneFrame` need
          - ✅ 1-1-e-2-8-2-2-1 Each counted frame comes to the player's routine before it ends
          - ✅ 1-1-e-2-8-2-2-2 Each frame not counted keeps the 25 bytes of `keepA` that the movement reads
          - 🚨 1-1-e-2-8-2-2-3 Every counted frame from control to the touch starts with the area's type, the swimming flag and the change of size of control, the previous A equal to A, the player's state 0, 1 or 2, and the jumpspring byte 0
            - 🚨 1-1-e-2-8-2-2-3-2 At control and at the end of every counted frame before the touch, the player's state is 0, 1 or 2 (not climbing) and the jumpspring byte is 0 (assumed: `state`)
            - ✅ 1-1-e-2-8-2-2-3-1 At the start of every frame from control to the touch, bit 7 of A and B of the frame before equals that of A and B
          - 🚨 1-1-e-2-8-2-2-4 Each frame finishes its movement within the frame, from a position far from the ends of its range, and after the scroll handler changes the horizontal bytes only as `After` allows
            - ✅ 1-1-e-2-8-2-2-4-1 No frame ends during the movement, between the player's routine and the scroll handler
            - ✅ 1-1-e-2-8-2-2-4-2 While the frames from control follow `hstep`, his position at the start of each of the first 233 frames is at least 8 px from both ends of its range
            - 🚨 1-1-e-2-8-2-2-4-3 From the scroll handler to the frame's end the horizontal bytes, the facing and the position change only as `After` allows
              - ✅ 1-1-e-2-8-2-2-4-3-1 The moving direction, the running speed and the stored speed at the frame's end are those at the scroll handler
              - 🚨 1-1-e-2-8-2-2-4-3-2 After frames that all follow `hstep`, a frame that moves right at the scroll handler and ends with speed 0 ends at least 1 px behind its position there or at most 1 px past its start, and on frames 1 to 8 a frame that ends with speed 0 and subspeed 0 keeps the scroll handler's facing (assumed: `posW`, `OnFrames.platNo`, `OnFrames.hyQ`, `OnFrames.injQ`, `OnFrames.areaW`, `faceJ`)
                <details><summary>3 lines of proved parts (the parent's own assumptions remain)</summary>

                - ✅ 1-1-e-2-8-2-2-4-3-2-1 At the scroll handler the stored speed is the absolute value of the speed
                - ✅ 1-1-e-2-8-2-2-4-3-2-2 From the scroll handler to its end a frame keeps the facing and the subspeed, or it ends with speed 0 and subspeed 0
                - ✅ 1-1-e-2-8-2-2-4-3-2-3 A frame that moves right at the scroll handler ends with the collision bits blocking neither side or only Left, or with speed 0

                </details>
          - ✅ 1-1-e-2-8-2-2-5 A counted frame ends with the game not paused, and a frame not counted ends paused
          - ✅ 1-1-e-2-8-2-2-6 On the frames before the touch no store through an index or a pointer writes the pause byte, the area's type, the swimming flag or the change of size
          - ✅ 1-1-e-2-8-2-2-7 On the frames before the touch no store through an index or a pointer writes A and B, A and B of the frame before, the moving direction, the running speed or the stored speed
      - ✅ 1-1-e-2-8-3 A frame on which the side he presses is blocked follows `hstep` or leaves the speed 0, and is a `OneFrame`
    - 🚨 1-1-e-2-9 On frames 1 to 8 the vertical bytes follow `vstep`, and the collision routine does what it does on the machine at control
      - ✅ 1-1-e-2-9-1 From the player's routine to the scroll handler the vertical bytes follow `vstep`
      - 🚨 1-1-e-2-9-2 On frames 1 to 8 the frame outside the movement routine keeps the vertical bytes, except the vertical force that a jumpspring's landing sets
        - ✅ 1-1-e-2-9-2-1 At the player's routine the vertical bytes and A are those of the frame's start, and A of the frame before equals A
        - 🚨 1-1-e-2-9-2-2 On frames 1 to 8 the frame keeps the vertical bytes from the scroll handler to its end, except the vertical force that a jumpspring's landing sets (assumed: `vAfter`)
          <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

          - ✅ 1-1-e-2-9-2-2-1 From the scroll handler to the frame's end the vertical force down, the jump's origin, the jump's halt value and A do not change
          - ✅ 1-1-e-2-9-2-2-2 From the scroll handler to its end a frame keeps the vertical force, or it ends on the ground with the value that a jumpspring's landing stores

          </details>
      - 🚨 1-1-e-2-9-3 On frames 1 to 8, from the scroll handler to the frame's end, the collision routine does what it does on the machine at control with the same position, height and vertical state (assumed: `box`)
    - 🚨 1-1-e-2-10 Each counted frame before the touch, read from the machines (`frOf`), is a `TopSpeed.Frame` that starts and ends with the bytes of the machines
      - ✅ 1-1-e-2-10-1 Each frame from control that meets `CollideE` from the scroll handler to its end is a `TopSpeed.Frame` with the start and the end of its machines
      - ✅ 1-1-e-2-10-2 At the start of every frame from control to the touch the collision bits are one of the four values of `collBits`: only Left and Right can be blocked
      - 🚨 1-1-e-2-10-3 After the scroll handler each frame before the touch meets `CollideE`: the speed stays or becomes 0, the subspeed stays, and the position stays, goes 1 px back, or, if he is not moving right, goes right to at most 1 px past max(start, screen's left edge) (assumed: `collide`, `CollideS`, `posW`, `clampR`, `OnFrames.hyQ`, `OnFrames.injQ`, `OnFrames.areaW`, `OnFrames.platNo`)
        <details><summary>38 lines of proved parts (the parent's own assumptions remain)</summary>

        - ✅ 1-1-e-2-10-3-1 Each frame before the touch ends with the speed of the scroll handler or with speed 0
        - ✅ 1-1-e-2-10-3-2 A frame that does not end with speed 0 and subspeed 0 ends with the subspeed of the scroll handler
        - ✅ 1-1-e-2-10-3-3 One call of the collision push returns to its caller from any entry speed and stack, and keeps the position or moves it by 1 px as its branch says
        - ✅ 1-1-e-2-10-3-4 The clamp at the screen's edge returns to its caller, with the position congruent to the chosen screen edge minus the amount the routine selects
        - ✅ 1-1-e-2-10-3-5 If a frame's trace is cut into pieces that write no position byte, push calls and edge clamps, the position at the last cut is that at the first plus the sum of the pieces' effects
        - ✅ 1-1-e-2-10-3-6 If `Ready` holds at every reached cut, the trace from the scroll handler to the frame's end splits into ordinary instructions, pushes and clamps, and the position changes by the sum of their effects
        - ✅ 1-1-e-2-10-3-7 From the scroll handler to the frame's end only nine instructions write the position by its address, and four conditions on single instructions make every reached cut `Ready`
        - ✅ 1-1-e-2-10-3-8 A frame that moves right at the scroll handler and ends with that speed, or that calls neither the push nor the clamp after it, ends at the position of the scroll handler
        - ✅ 1-1-e-2-10-3-9 After the scroll handler every clamp at the screen's edge comes before every push, and a chain of pieces has at most one clamp
        - ✅ 1-1-e-2-10-3-11 At control the screen's left edge is behind his position
        - ✅ 1-1-e-2-10-3-12 The scroll handler moves the screen's left edge only when the scroll is allowed, and by at most the frame's scroll amount
        - ✅ 1-1-e-2-10-3-13 On each counted frame above ground the screen's left edge at the end is at most the largest of his start, the edge at the start and his end position
        - ✅ 1-1-e-2-10-3-14 At the scroll handler of each counted frame above ground the platforms' force on the scroll is 0
        - ✅ 1-1-e-2-10-3-15 From the player's routine to the scroll handler a frame keeps the scroll's three bytes and the screen's left edge
        - ✅ 1-1-e-2-10-3-16 At the scroll handler his pixel is that of his arrival at the player's routine plus the byte the move stores; if he moves right there, his pixel is not left of that at the arrival
        - ✅ 1-1-e-2-10-3-17 From a frame's start to the player's routine the side collision's timer falls by one at most, and the place byte, the lock and the screen's left edge do not change
        - ✅ 1-1-e-2-10-3-18 When the right edge is 255 px right of the left edge, after the clamp at the screen's edge he is at the left edge or at most 255 px right of it
        - ✅ 1-1-e-2-10-3-19 At the end of each counted frame above ground the screen's right edge is 255 px right of the left edge (modulo 2¹⁶), and the left edge's page is not 255
        - ✅ 1-1-e-2-10-3-20 On a counted frame that ends with the side collision's timer at most 1, his pixel and his page at the end are those of the instruction after the scroll handler's call
        - ✅ 1-1-e-2-10-3-21 If at the scroll handler he is at or left of the screen's left edge and the frame starts at or right of it, his position at the scroll handler is less than 1 px past that of the start
        - ✅ 1-1-e-2-10-3-22 A store through an index from a base from which no index reaches the side timer does not write the timer
        - ✅ 1-1-e-2-10-3-23 A counted frame that moves right at the scroll handler, ends there with speed 0 and does not end with the side timer at the push's value ends at the screen's left edge and was not right of it at the scroll handler
        - ✅ 1-1-e-2-10-3-24 After the scroll handler, a store that may reach the side timer, outside the area parser's code and the head's collision with a block, does not write the timer
        - ✅ 1-1-e-2-10-3-25 A store that may reach the side timer in the area parser's code or in the head's collision with a block does not write the timer, unless it is a store through a pointer or the store of the castle's loop of rows
        - ✅ 1-1-e-2-10-3-26 On a frame that starts with the block buffer's column below 32 and the block objects' offset 0 or 1, where no store through an index or a pointer writes them and the castle's loop starts at a row of at most 10, no store after the scroll handler writes the side timer
        - ✅ 1-1-e-2-10-3-27 Every frame of part f's run up to the touch's frame starts with the block buffer's column below 32 and the block objects' offset 0 or 1, and no store through an index or a pointer writes them
        - ✅ 1-1-e-2-10-3-28 On a frame whose area parser, after the scroll handler, reads through the area data's pointer at control and loads only even offsets up to the end mark, the castle's loop of rows starts at a row of at most 10
        - ✅ 1-1-e-2-10-3-29 A frame that starts with the area data's pointer of control and the area parser's four offsets even, whose stores after the scroll handler's call miss the pointer and whose staircase reads inside its row table, ends so, and its castle's loop of rows starts at a row of at most 10
        - ✅ 1-1-e-2-10-3-30 On part e's run every frame up to the touch's frame, counted or not, starts with the master timer control 0
        - ✅ 1-1-e-2-10-3-31 On part e's run every counted frame ends with the side timer at most the push's value and, when it ends with that value, with the speed 0, so the next frame moves him at most 1 px up to the scroll handler
        - ✅ 1-1-e-2-10-3-32 On part e's run a counted frame that ends at the position of the scroll handler with the side timer at the push's value runs the clamp after the scroll handler, or the push again after a call of it that moved him
        - ✅ 1-1-e-2-10-3-33 On part e's run, on a counted frame where at the scroll handler he is right of the screen's left edge and the clamp runs after it, he is there at least 240 px right of the left edge; where at the scroll handler the scroll is not allowed and his pixel is the left edge's, the first clamp after it keeps his position
        - ✅ 1-1-e-2-10-3-34 On part e's run a counted frame that ends at the position of the scroll handler with the side timer at the push's value runs the clamp after the scroll handler, or, after a call of the push that moved him, the push again from the platforms' side collision
        - ✅ 1-1-e-2-10-3-35 On part e's run, a counted frame on which no instruction from the scroll handler on is at a platform routine's entry, and which ends at the position of the scroll handler with the side timer at the push's value, runs the clamp after the scroll handler
        - ✅ 1-1-e-2-10-3-36 On part e's run, if each counted frame ends with the scroll lock 0 and, with the side timer at most 1, with the place byte equal to his place modulo 256, then after counted frames that all follow `hstep` from control he is less than 240 px right of the left edge at the next scroll handler
        - ✅ 1-1-e-2-10-3-37 If the walk's table checks on the ROM, a frame in control that starts with the enemy slots' marked kinds and with the start facts of `AreaInv.frame_inv` (`AreaInv.Inv`, `SideAcross.FactsAt`, the jumpspring byte 0), with `AreaInv.StairIn` on the frame and `AreaInv.MissA` and `UpdW` at every instruction from the scroll handler's call on, reaches no platform's routine after the scroll handler and ends with the marked kinds (the route does not use it)
        - ✅ 1-1-e-2-10-3-38 With the walk's check on the ROM, a frame in control with the start facts of `AreaInv.frame_inv` and `AreaInv.StairIn`, that reaches the scroll handler with the scroll lock 0 and not below the screen, and whose later stores through an index or a pointer miss these two bytes and the area data's pointer, ends with the scroll lock 0
        - ✅ 1-1-e-2-10-3-39 With the walk's check on the ROM, a frame in control with the start facts of `AreaInv.frame_inv` and `AreaInv.StairIn`, that reaches the scroll handler with the injury timer 0, after which no instruction is at a platform's entry or stores his position by address outside the push and the clamp, and whose later stores through an index or a pointer miss the area data's pointer, the injury timer, his pixel, the left pixel, the place byte, the side timer and (except `STA Rel,Y`) `Rel`, ends with the place byte equal to his pixel minus the left pixel modulo 256

        </details>
        - 🚨 1-1-e-2-10-3-10 On a frame before the touch that does not move right at the scroll handler, a push to the right ends at most 1 px past the larger of the frame's start and the screen's left edge (assumed: `collide`)
      - ✅ 1-1-e-2-10-4 A run that touches the pole more than 745 frames after control does not reach 1-2 before frame 1748
      - ✅ 1-1-e-2-10-5 On the frames before the touch no store through an index or a pointer writes the collision bits
      - ✅ 1-1-e-2-10-6 On the frames before the touch no store through an index or a pointer writes the speed
- 🚨 1-1-f On every run, Mario does not enter the castle before frame 366 after control above ground (frame 1218 on the TAS)
  - ✅ 1-1-f-1 If, moving at top speed from where his feet enter the height above the flagpole's base, Mario is still more than 32/256 px short of the pole's range on some frame no earlier than 3 frames before landing, he cannot grab the pole by a jump after landing
  - ✅ 1-1-f-2 Over all takeoff speeds and ways of pressing A, a jump rises at the height of a direct grab of the flagpole only on frame 2 if slow and frame 1 if fast, and its earliest frames on a block and on the ground are those of the page's table
  - ✅ 1-1-f-3 Mario stopped by a hit beside the flagpole's base does not reach the pole's range by a fast jump from the stored speed
  - ✅ 1-1-f-4 From the touch states listed on the page, Mario does not enter the castle earlier than 126 frames after touching the pole
  - ✅ 1-1-f-5 If a run satisfies `Run`, then, with frame 0 the first controllable frame above ground, Mario does not enter the castle before frame 366
  - 🚨 1-1-f-6 On every real run from control above ground, the frames up to the touch follow part f's models of the approach, the jump and the touch, and after the touch the castle flag comes as on the checked touches
    - ✅ 1-1-f-6-1 On a real frame whose routine write ends one pass of the side check, the position when the page is read is at or right of the left end of the pole's range
    - ✅ 1-1-f-6-2 On a real run of the change out of the side pipe, the machine at control above ground has the castle flag down and is the start of a frame in control, and no machine from there up to the touch has the castle flag
    - 🚨 1-1-f-6-3 On a direct grab, the frames from the takeoff to the touch are a path of `Jump.arcSucc` from the ground that ends at the touch's height and rising state (assumed: `path`, `atY`, `atRising`)
    - 🚨 1-1-f-6-4 Before a direct grab, Mario is left of where his feet get over the base on some frame, and from then to the landing he falls below the base's top, as on a checked case whenever his feet are over it (assumed: `order`, `left`, `air`)
    - 🚨 1-1-f-6-5 Before a direct grab by a slow jump, the fall to the landing starts by a jump or by a step off a block (the base, if one row up), and each of its frames follows `fallNext` (assumed: `fall`)
    - 🚨 1-1-f-6-6 Near the flagpole Mario stands only on the ground or on a block up to 8 rows up, no block above him changes a fall, the only block 1 row up that he can step off is the base, and a step off keeps a fall force left by a jump
    - 🚨 1-1-f-6-7 From the landing up to the grab, each frame beside the flagpole's base keeps Mario left of its side or runs the collision routine as on one of the checked cases (assumed: `land`, `hop`)
    - 🚨 1-1-f-6-8 If the frame before the landing pushes Mario 1 px to the right, the landing frame's speed is that of the movement routine in the air from speed 0 with Left blocked (assumed: `mask`)
    - 🚨 1-1-f-6-9 Before a direct grab by a fast jump, every counted frame writes `|v₂|` into the stored speed or keeps it, and the takeoff reads a stored speed of at least the air threshold (assumed: `reads`)
      <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-f-6-9-1 A counted frame before the touch that starts with the speed 0 ends with the stored speed `|v₂|` or keeps the stored speed and the moving direction, and one that starts on the ground and reads no jump ends with `|v₂|`
      - ✅ 1-1-f-6-9-2 Every counted frame before the touch ends with the stored speed `|v₂|` or keeps that of the frame before, so a fast jump reads a speed written after the landing or the landing's, and neither gives a direct grab

      </details>
    - 🚨 1-1-f-6-10 After a direct grab by a slow jump, the counted frames for 124 frames after it, up to the castle entry, have the castle flag of a checked grab with the same fraction, or for 125 frames if the frame before moved left and the fraction is below 176/256 px (assumed: `flagAny`, `flagTight`)
    - 🚨 1-1-f-6-11 After a touch that is not a direct grab, the counted frames for 131 frames after it, up to the castle entry, have the castle flag of a checked touch at another height (assumed: `other`)
    - 🚨 1-1-f-6-12 From the checked touch state, two states reached in the same number of frames that differ only in the bytes echoing the buttons still differ only there after the same input (assumed: `GMerge`)
    - ✅ 1-1-f-6-13 On each counted frame up to the touch, and at `P₂(g)`, the fraction of Mario's position is a multiple of 1/16 px
    - 🚨 1-1-f-6-14 No enemy is near the flagpole on the frames before the touch: none touches Mario and none is there for him to bounce off
    - 🚨 1-1-f-6-15 Mario comes to the flagpole from the left without going over it and coming back
    - ✅ 1-1-f-6-16 On a real frame that touches the pole, the position at the end of the move before the write is at or right of the left end of the pole's range
    - 🚨 1-1-f-6-17 Up to the touch, no store through an index or a pointer puts a coin's tile or a misplaced pole's tile into the block buffers or writes the block objects' offset, the player's number, the block buffer's column or the screen buffers' control byte, coin reads are in the block buffers, and the staircase reads its row table inside the table (assumed: `bufAll`, `keepB`, `bKeep`, `coinBuf`, `readC`, `stairRow`, `keepA`, `slots`, `rdB`)
      <details><summary>26 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-f-6-17-1 A frame-start condition that puts the pole's tiles of a RAM range in the pole's column survives every instruction whose writes pass a value-aware check, and an actual load in that range then meets `TileRead`
      - ✅ 1-1-f-6-17-2 `TileRead` on each instruction of the touch's frame up to the write follows from the map of pole tiles at control and from conditions on single stores and reads
      - ✅ 1-1-f-6-17-3 Every side-check read near the pole up to the write is in the RAM and in the block buffers, so `TileRead` follows from a bound on the height at the start of the side check and from the reads far from the pole
      - ✅ 1-1-f-6-17-4 On the touch's frame, if no store through an index or a pointer inside the collision routine writes the height, the height at each side check is below the bound of the routine's own check of it
      - ✅ 1-1-f-6-17-5 Every side-check read up to the write, far from the pole too, is in the RAM and in the block buffers, so a pole's tile read far from the pole is at the pole's column
      - ✅ 1-1-f-6-17-6 If no store through an index or a pointer on the frames up to the touch writes the block objects' offset or the player's number, no such store inside the collision routine of the touch's frame writes the height
      - ✅ 1-1-f-6-17-7 A store through an index whose base no index brings onto the block objects' offset, the player's number or the block buffers does not write them, and an `STA` of a byte that is not a pole's tile puts no pole's tile into the block buffers
      - ✅ 1-1-f-6-17-8 At control the area parser's sum 16·col + 16·p(N) + S is 384 px past the screen's left edge, the rule of one frame keeps this, and a real frame follows the rule up to `UpdScrollVar` when no store through an index or a pointer writes the parser's bytes
      - ✅ 1-1-f-6-17-9 Every frame in control follows a weak rule of the area parser that keeps its invariant for every number of tasks left, so under per-frame conditions the invariant holds at every frame's start of a run
      - ✅ 1-1-f-6-17-10 On the route's frames up to the touch the area parser's invariant holds at every frame's start, so at the touch's frame `TileCol` follows from the one-state condition `TileSlot`
      - ✅ 1-1-f-6-17-11 `TileCol` follows from a `TileSlot` that bounds the read's column only when Mario's page is two before the pole's, and under the strict rule of each frame the scroll counter of 32 px plus the edge's move stays below 256
      - ✅ 1-1-f-6-17-12 If the screen buffers' control byte is not 6 at `UpdScrollVar`, the area parser keeps `JV` on every frame up to the touch
      - ✅ 1-1-f-6-17-13 A frame with the screen buffers' control byte 6 at `UpdScrollVar` keeps `JV` when the counter of 32 px plus 3 times the tasks left is below 32 there
      - ✅ 1-1-f-6-17-14 If the area parser stores a pole's tile only once its column has come to the pole's, a far side read at the pole's column on the touch's frame reads a pole's tile only when the parser's column has come to the pole's
      - ✅ 1-1-f-6-17-15 A frame that starts with the area parser's lag `S + 3·N` below 157 ends so when, at each `UpdScrollVar`, the control byte is not 6 or the lag is below 157, and with this bound the scroll counter does not wrap
      - ✅ 1-1-f-6-17-16 If each store of a pole's tile is in the ring's column of the area parser's column or comes after the parser has reached the pole, every frame keeps the map that the block buffers hold no pole's tile before the parser's column comes to the pole's
      - ✅ 1-1-f-6-17-17 On each frame before the touch the block buffers hold no coin's tile, so the screen buffers' control byte is not 6 at `UpdScrollVar`
      - ✅ 1-1-f-6-17-18 At the start of each frame up to the touch the block buffer's column is the area parser's column mod 32, so the parser's store of a column writes in the ring's column of the parser's column
      - ✅ 1-1-f-6-17-19 On the frames up to the touch, no store through an index or a pointer writes the screen buffers' control byte or the block buffer's column, except a few stores through a pointer and stores in two of the area parser's loops
      - ✅ 1-1-f-6-17-20 On a frame that starts with the block objects' offset 0 or 1, no store through an index or a pointer writes the screen buffers' control byte except in the castle's loop of rows and at the store of `RenderUnderPart`
      - ✅ 1-1-f-6-17-21 On the frames before the touch, if the staircase reads its row table inside the table, no store through an index or a pointer writes the screen buffers' control byte except in the castle's loop of rows
      - ✅ 1-1-f-6-17-22 On the frames up to the touch, also after a store of the routine, the mode or the task, no store through an index or a pointer but the parser's writes the block buffer's column except a few stores through a pointer
      - ✅ 1-1-f-6-17-23 On the touch's frame, a touch needs his position in the pole's range with no condition on the side check's reads far from the pole
      - ✅ 1-1-f-6-17-24 On the frames before the touch, if the staircase reads its row table inside the table and the stores after the scroll handler's call miss the area data's pointer, no store of the castle's loop of rows writes the screen buffers' control byte through an index or a pointer
      - ✅ 1-1-f-6-17-25 On the frames up to the touch that start with the block objects' offset 0 or 1, before the first store of the routine, the mode or the task, the head's two stores into the block buffers do not write the block buffer's column
      - ✅ 1-1-f-6-17-26 On the frames up to the touch that start with the block objects' offset 0 or 1, before the first store of the routine, the mode or the task, the store of BlockObjMT_Updater where the saved rows and low bytes have allowed values does not write the block buffer's column

      </details>
      - 🚨 1-1-f-6-17-27 If at control the block objects' saved rows and low bytes have allowed values and B is the parser's column, then up to the touch, before each frame's first store of the routine, the mode or the task, every instruction has those bytes at allowed values (assumed: `keepA`, `slots`, `keepB`, `bufAll`, `coinBuf`, `readC`, `bKeep` away from the updater's store, `rdB`)
      - 🚨 1-1-f-6-17-28 If the block buffers hold no coin's tile at control, every frame up to the touch's frame starts so, and no instruction before the touch's first store of the routine, the mode or the task is the store of ErACM (assumed: `coinBuf`, `readC`)
      - 🚨 1-1-f-6-17-29 If at control the block objects' saved rows and low bytes have allowed values and B is the parser's column, every frame up to the touch's frame starts so (assumed: `keepA`, `slots`, `keepB`, `bufAll`, `coinBuf`, `readC`, `bKeep` away from the updater's store, `rdB`)
      - 🚨 1-1-f-6-17-30 On the frames up to the touch that start with the block objects' offset 0 or 1, the player's number 0, the saved rows and low bytes at allowed values and B the parser's column, before the first store of the routine, the mode or the task, those bytes keep allowed values at every instruction, and the vine's store into the block buffers does not write the block buffer's column (assumed: `slots`, `keepB`, `keepA` at the stores into the two screen buffers and the vine's table)
      - 🚨 1-1-f-6-17-31 On the frames up to the touch that start with the block objects' offset 0 or 1, before the first store of the routine, the mode or the task, HandleEToBGCollision's store into the block buffers does not write B when its row Y is not the row of B in the second block buffer (assumed: `keepB`, `keep.cleanE`)
      - 🚨 1-1-f-6-17-32 On the frames up to the touch that start with the block objects' offset 0 or 1, before the first store of the routine, the mode or the task, HandleEToBGCollision's store into the block buffers does not write B at any row (assumed: `keepB`, `keep.cleanE`, `rdB`)
    - 🚨 1-1-f-6-18 On the touch's frame, neither the edge store nor the head's collision brings Mario into the pole's range after the move, and `P₂(g)` is the position at the end of the move (assumed: `edge`)
      <details><summary>2 lines of proved parts (the parent's own assumptions remain)</summary>

      - ✅ 1-1-f-6-18-1 On the touch's frame, if only the move routine's stores with the index 0 write the position through an index or a pointer, the head's collision routine keeps the position
      - ✅ 1-1-f-6-18-2 A frame that starts in the idle loop in control and whose every instruction meets `CleanK` of `guardK` comes to the end of the move at one instruction at most

      </details>
    - ✅ 1-1-f-6-19 A whole frame in control that starts with the castle flag down and the fraction a multiple of 1/16 px, with every instruction meeting a condition on one machine, ends so, and ends at the start of a frame in control if no instruction writes the routine, the mode or the task by its address
    - 🚨 1-1-f-6-20 The frames from control up to the touch are consecutive frames of the real run that each start in control, and those before the touch's frame end in control
      - ✅ 1-1-f-6-20-1 Each frame from control up to the touch, counted or not, starts in the idle loop in control
      - 🚨 1-1-f-6-20-2 No instruction of a frame before the touch's frame, counted or not, writes the routine, the mode or the task byte by its address (assumed: `noStore`)
      - ✅ 1-1-f-6-20-3 Each counted frame up to the touch is the real frame from the machine where it starts, and the `lag` frames between counted frames keep the castle flag down, the fraction a multiple of 1/16 px and the start of a frame in control
    - 🚨 1-1-f-6-21 Each instruction of each frame from control up to the touch, the `lag` frames too, meets `CleanK` of `guardE`: no store through an index or a pointer writes a protected byte (assumed: `keep.cleanE`)
    - ✅ 1-1-f-6-22 The machines from the touch up to the castle entry `c` are the ends of counted frames of the same real run
- 🚨 1-1-g On a real run, 1-2 does not start before the first point of the 21-frame grid at or after `E + T + D + 107`, where `D ≥ 33`
  - ✅ 1-1-g-1 If the parts' lower bounds hold and each frame follows the rules of the timer, the grid and the star flag, 1-2 does not start before frame 1748
  - 🚨 1-1-g-2 On a real run, the castle entry leaves the counters `flag` asks, each frame up to the level change follows the star flag's rule with any input, and the level changes on task 5
    - ✅ 1-1-g-2-1 If the machine just after the castle entry meets `Good`, then with any input each frame up to the level change follows the star flag's rule
    - 🚨 1-1-g-2-2 On a real run, the machine on the first frame `G` after the castle entry where the area parser is done meets `Good`, and the entry leaves task 2 and the flag's height (assumed: `Good`)
      - ✅ 1-1-g-2-2-1 Under `Good`, the star flag's rule holds also when the floating number's height, the flagpole score's number, Mario's x by one pixel and the screen's left and right x vary
      - 🚨 1-1-g-2-2-2 From the movie's touch's end, rows of abstract states reach the castle entry with any input, Start included
      - 🚨 1-1-g-2-2-3 On the frames from the castle entry to the first frame `G` where the area parser is done, the star flag's counters follow the rule (assumed: `pre`)
    - 🚨 1-1-g-2-3 After the castle entry, two states reached in the same number of frames that differ only in the pad's bytes differ only there after the same input (assumed: `GMerge`)
    - ✅ 1-1-g-2-4 Under `Good`, the level changes on a frame that begins with the star flag's task 5
    - ✅ 1-1-g-2-5 After the castle entry, with any input, a frame that ends paused keeps the star flag's counters and the condition `Good`
- 🚨 0-0-0 Away from platforms, vines, pipes and similar objects, each real frame follows `Frame`, `hstep` and `vstep`, and Mario moves right at most 2.5 px per frame
  - ✅ 0-0-0-1 Away from platforms, vines, pipes and similar objects, Mario never moves right by more than 2.5 px per frame
  - ✅ 0-0-0-2 From the start of 1-1, in the open area, Mario moves right at most 2.5·n − 38.375 px in n ≥ 28 frames
  - 🚨 0-0-0-3 On the real console, with any buttons, each frame changes Mario's speed and position only as `Frame`, `hstep` and `vstep` say
    - 🚨 0-0-0-3-1 Each real frame has the form of `Frame`: the speeds, subspeeds and positions at its start and end are those of a `Frame` (assumed: `ReadFrame`)
    - ✅ 0-0-0-3-2 From the player's routine to the scroll handler, a real frame changes the horizontal state as `hstep` says, moves the position by 16·v', and changes the vertical state as `vstep` says
    - 🚨 0-0-0-3-3 In a frame, only the 5 checked routines write Mario's speed, subspeed and position (assumed: `before`, `after`, `collide`)
    - 🚨 0-0-0-3-4 Each of the 5 routines changes the speed and the position only by the bytes it was checked on
    - 🚨 0-0-0-3-5 A run that presses Start or Select still meets the top speed bound and the reach
    - 🚨 0-0-0-3-6 The NES written in Lean runs the game's code on each frame as the real console does
