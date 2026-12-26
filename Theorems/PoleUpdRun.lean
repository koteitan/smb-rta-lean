import Theorems.PoleEnemy

/-!
# Above ground: the block objects' saved rows and low bytes and the block buffer's column, by one induction on the instructions of a frame

Round 43 (`PoleUpd`) showed that the store of `BlockObjMT_Updater` does not write the block buffer's column `B` where the machine has `PoleUpd.InvU` (the block
objects' saved rows and low bytes at allowed values), and that a step keeps `InvU` when its instruction meets `PoleUpd.KeepV`. Round 44 (`PoleSaved`) took
`KeepV` at the area parser's store of a column from the walk of `PoleBcol`, which knows the store's target. But the walk of `PoleBcol` needs, at every other
instruction of the frame, that no store through an index or a pointer writes `B` (`PoleBcol.frames_bcol`, `hct`), and `PoleJoin.Run.bNoW` gave that with the
field `bKeep` at the updater's store where the machine has no `InvU`: a cycle (round 44's verifier).

Here the two facts are proved together, by one induction on the instructions of a frame (`joint_frame`): up to an instruction `d` before the frame's first store
of the routine, the mode or the task by its address,

* every instruction before `d` but the parser's store writes `B` through no index or pointer: at the updater's store with `InvU` by the walk of `PoleUpd`, at
  the other places by what `PoleJoin.Run.bNoW` uses (`bNoW_at`: the walks of `PoleUpd`, `PoleUncut` and `PoleErase` and the field `bKeep` at the places that
  they leave);
* so the walk of `PoleBcol` knows the target of each parser's store up to `d` (`PoleBcol.frame_bcol_pre`): it writes no saved byte;
* so each instruction before `d` meets `KeepV` where it meets `KeepA` (`PoleUpd.keepV_of_A`), and the machine at `d` has `InvU` (`PoleUpd.upd_frame`).

From frame to frame (`joint_frames`): every frame up to the touch's frame starts with `InvU` and with `PoleBcol.BInv` (`B` is the parser's column mod 32), from
both at control, `KeepA` on the instructions before each frame's first such store, and the field `bKeep` only away from the updater's store on frames that
start with `PoleOffset.InvS`, before that store (`hb3`). No part of the updater's store is asked of `bKeep` there.

The field `bKeep` of `PoleJoin.Run` is now asked at the updater's store (on a frame that starts with `InvS`, before the frame's first such store) only on a frame
that does not start with both `InvU` and `BInv` (`AskedU`, a condition on the frame's start); `bNoW_of` gives `PoleJoin.Run.bNoW` from that field and `KeepA`.
With `InvU` and `BInv` at control (`PoleUpdCtl.invU₀`, `PoleParserRun.bInv₀`) no frame up to the touch's frame is such a frame (`askedU_none`).

Round 46 (`1-1/f-6-17-30-PoleEnemy.md`): `joint_frame` takes the step of `InvU` as a hypothesis (`joint_frameP`). On a frame that starts with
`PoleEnemy.InvC` (the player's number 0) it comes from the walk of `PoleEnemy`, which needs `KeepA` only at the stores of `PoleEnemy.resAt` (the screen buffers and
the vine's table) and the new one-state field `slots` (`PoleEnemy.SlotsOK`); on the other frames from the walk of `PoleUpd` with `KeepA` everywhere
(`joint_frameF`). So the field `keepA` is asked only where `AskA` holds: on a frame that does not start with `PoleOffset.InvS` and `InvC`, or at a store of
`resAt`.

Round 49 (`1-1/f-6-17-32-PoleEToBGRead.md`): at `HandleEToBGCollision`'s store on a frame that starts with `InvS`, before the frame's first such store,
`bNoW_at` uses the second walk of `PoleUpd` (`PoleUpd.e_framesR`) at every row, with the field `rdB` (`hrB`), so `PoleUpd.ResidU` no longer has that store.

There is no game data in this file. Page: `1-1/f-6-17-29-PoleUpdRun.md`.
-/

namespace Smbrta.PoleUpdRun

open PipeEntryRule (trace)
open PoleBcol (NoW BInv BcR)
open PoleUpd (InvU KeepA)

variable {sy : Syms} {m0 : Machine} {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine}

/-- **Where the field `PoleJoin.Run.bKeep` is still asked at the updater's store** (round 45), at the instruction `k` of the frame of `M` with the input `i`: at
the updater's store on a frame that starts with `PoleOffset.InvS`, before the frame's first store of the routine, the mode or the task by its address, the frame
does not start with both `InvU` and `BInv` -/
def AskedU (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  (trace M i k).pc = (PoleUpd.upOf sy m0).st → PoleOffset.InvS sy m0 M → (∀ j, j < k → FrameKeep.CtlStore sy (trace M i j) = false) →
    ¬ (InvU sy m0 M ∧ BInv (PoleBcol.bcOf sy m0) M)

/-- round 46: **Where the field `PoleJoin.Run.keepA` is still asked**, at the instruction `k` of the frame of `M` with the input `i`: on a frame that does not
start with `PoleOffset.InvS` and `PoleEnemy.InvC`, or at a store of `PoleEnemy.resAt` (the screen buffers and the vine's table) -/
def AskA (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  PoleOffset.InvS sy m0 M → PoleEnemy.InvC sy m0 M → PoleEnemy.resAt sy (trace M i k).prg (trace M i k).prgMask (trace M i k).pc = true

/-- `AskA` holds everywhere on a frame that does not start with `InvC` -/
theorem askA_of_not {m0 M : Machine} {i : UInt8} {k : Nat} (h : ¬ PoleEnemy.InvC sy m0 M) : AskA sy m0 M i k := fun _ hC => absurd hC h

/-- `KeepA` where `AskA` holds gives `PoleEnemy.KeepA2`: at a store of `resAt` `AskA` holds -/
theorem keepA2_of_ask {m0 M : Machine} {i : UInt8} {k : Nat}
    (h : AskA sy m0 M i k → KeepA sy m0 (trace M i k)) : PoleEnemy.KeepA2 sy m0 (trace M i k) := fun hf hs hr =>
  PoleEnemy.keepA2_of_A (h fun _ _ => hr) hf hs hr

/-! ## One instruction: no store writes `B`, with the field `bKeep` at this instruction -/

/-- **At an instruction of a frame up to the touch's frame but the parser's store, no store through an index or a pointer writes `B`**, from `hb`: the field
`bKeep` at this instruction (at a place of `PoleUpd.ResidU` and `PoleErase.Asked`). Away from those places: the walks of `PoleUncut` (away from
`PoleNear.ResidB`), of `PoleUpd` (the head's two stores, the updater's store with `InvU` and, from round 46, the vine's store, on a frame that starts with
`PoleOffset.InvS`, before the frame's first store of the routine, the mode or the task by its address; the field `keepB` as `hkb`) and of `PoleErase` (no such instruction is at the store of `ErACM`
on a frame that starts with the coin's map; the fields `coinBuf` and `readC` as `hcb` and `hrd`). This is the proof of round 44's `PoleJoin.Run.bNoW` -/
theorem bNoW_at (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    {n : Nat} (hn : n < Fr.ix g) (k : Nat)
    (hb : PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k → PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k →
      BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hf : (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame) (hpc : (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store) :
    NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  have hU := PoleUpd.upd_frames hcK (PoleNear.nCheck_d hcN) Fr hs0 h0 hkb
  by_cases hr : PoleNear.ResidB sy m0 (trace (Fr.all n) (Fr.inp n) k)
  · by_cases hu : PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k
    · by_cases ha : PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k
      · exact PoleBcol.b_of_R (hb hu ha)
      · obtain ⟨h1, h2, h3⟩ := PoleErase.of_not_asked ha
        exact absurd h2 (PoleErase.frames_erase_pre hcK (PoleNear.nCheck_e hcN) Fr hs0 h0 hn (hcb n hn) (hrd n hn) h3 k h1 hf)
    · by_cases hh : PoleHead.ResidH sy m0 (Fr.all n) (Fr.inp n) k
      · obtain ⟨h1, h2, h3, h4⟩ := PoleUpd.of_not_residU hh hu
        obtain ⟨hv1, _, _⟩ := PoleUpd.dCheck_v (PoleNear.nCheck_d hcN)
        obtain ⟨he1, _, _, _, _⟩ := PoleUpd.dCheck_e (PoleNear.nCheck_d hcN)
        by_cases he : (trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).eSt
        · exact PoleUpd.e_framesR hcK (PoleNear.nCheck_d hcN) Fr hs0 h0 hkb hrB n hn h2 k h4 hf he
        have hr' : PoleUpd.residU (PoleUpd.upOf sy m0) (trace (Fr.all n) (Fr.inp n) k).pc (PipeWrites.opAt (trace (Fr.all n) (Fr.inp n) k)) = false := by
          rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> simp [PoleUpd.residU]
        refine (hU n hn h2).2 k h4 hf hpc hr' ?_ (Or.inl he)
        rcases h3 with h3 | h3 | h3
        · exact Or.inl (by rw [h3]; exact hv1)
        · exact Or.inl (by rw [h3]; exact he1)
        · exact Or.inr h3
      · obtain ⟨h1, h2, h3⟩ := PoleHead.of_not_residH hr hh
        obtain ⟨_, hne1, hne2, _⟩ := PoleUpd.dCheck_parts (PoleNear.nCheck_d hcN)
        obtain ⟨_, _, hne3, hne4, _⟩ := PoleUpd.dCheck_e (PoleNear.nCheck_d hcN)
        have hb' : PoleNear.residB (PoleNear.nearOf sy m0) (trace (Fr.all n) (Fr.inp n) k).pc
            (PipeWrites.opAt (trace (Fr.all n) (Fr.inp n) k)) = true := hr
        have h1' : PoleHead.residH (PoleHead.hpOf sy m0) [] (trace (Fr.all n) (Fr.inp n) k).pc
            (PipeWrites.opAt (trace (Fr.all n) (Fr.inp n) k)) = false := h1
        have hb'' : PoleNear.residB (PoleHead.hpOf sy m0).near (trace (Fr.all n) (Fr.inp n) k).pc
            (PipeWrites.opAt (trace (Fr.all n) (Fr.inp n) k)) = true := hb'
        have hhd : (trace (Fr.all n) (Fr.inp n) k).pc = (PoleHead.hpOf sy m0).hSt ∨ (trace (Fr.all n) (Fr.inp n) k).pc = (PoleHead.hpOf sy m0).tSt := by
          simp only [PoleHead.residH, hb'', Bool.true_and, Bool.and_eq_false_iff, bne_eq_false_iff_eq, List.contains_nil, Bool.not_false,
            Bool.and_true] at h1'
          exact h1'
        have hp : (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleUpd.upOf sy m0).st := by
          intro e
          rw [e] at hhd
          rcases hhd with h1' | h1'
          · exact hne1 h1'
          · exact hne2 h1'
        have hpE : (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleUpd.upOf sy m0).eSt := by
          intro e
          rw [e] at hhd
          rcases hhd with h1' | h1'
          · exact hne3 h1'
          · exact hne4 h1'
        exact (hU n hn h2).2 k h3 hf hpc (by show (PoleHead.residH (PoleHead.hpOf sy m0) [] _ _ && _ && _ && _) = false; rw [h1]; rfl) (Or.inl hp)
          (Or.inl hpE)
  · exact PoleUncut.uncut_frames hcK (PoleNear.nCheck_u hcN) Fr hs0 h0 n hn k hf hpc hr

/-- **The same, from the field `bKeep` away from the updater's store on frames that start with `PoleOffset.InvS`, before the frame's first store of the routine,
the mode or the task by its address** (`hb3`), where at that store the machine has `InvU` (`hI`): there `PoleUpd.ResidU` does not hold
(`PoleUpd.notInv_of_residU`), so `hb3` is never asked there -/
theorem bNoW_I (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hb3 : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k →
      ¬ ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
        ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    {n : Nat} (hn : n < Fr.ix g) (k : Nat)
    (hf : (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame) (hpc : (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store)
    (hI : (trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st → (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  refine bNoW_at hcK hcN Fr hs0 h0 hkb hrB hcb hrd hn k (fun hu ha => ?_) hf hpc
  by_cases hq : (trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
      ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false
  · exact absurd (hI hq.1 hq.2.2) (PoleUpd.notInv_of_residU (PoleUpd.dCheck_e (PoleNear.nCheck_d hcN)).1 hu hq.1 hq.2.1 hq.2.2)
  · exact hb3 n hn k hu hq ha

/-! ## One frame: `InvU` and `B` together -/

/-- **One frame up to the touch's frame that starts with `PoleOffset.InvS`, `InvU` and `BInv`**, with the step of `InvU` as a hypothesis (`hP`: up to each
instruction `d` before the frame's first store of the routine, the mode or the task by its address, the machine has `InvU` at `d` if no instruction before `d`
that is the parser's store of a column writes a saved byte): up to each such `d`, the machine has `InvU` at `d` and no instruction before `d` but the parser's
store writes `B` through an index or a pointer. By one induction on `d`: `hN` gives the second at `d` from `InvU` at `d`; with it the walk of `PoleBcol` knows the
target of the parser's store at each instruction up to `d` (`PoleBcol.frame_bcolF`), so that store writes no saved byte, and `hP` gives `InvU` at `d + 1`.
`hcN` holds the checks of `PoleUpd` and `PoleBcol`; `hkb` is the field `keepB` -/
theorem joint_frameP (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    {n : Nat} (hn : n < Fr.ix g) (hB : BInv (PoleBcol.bcOf sy m0) (Fr.all n))
    (hP : ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      (∀ j, j < d → (trace (Fr.all n) (Fr.inp n) j).pc = (PoleUpd.upOf sy m0).H.near.store → ∀ i ∈ PoleUpd.uI (PoleUpd.upOf sy m0),
        NoW i (trace (Fr.all n) (Fr.inp n) j)) → InvU sy m0 (trace (Fr.all n) (Fr.inp n) d))
    (hN : ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st → (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      InvU sy m0 (trace (Fr.all n) (Fr.inp n) d) ∧
      ∀ j, j < d → (trace (Fr.all n) (Fr.inp n) j).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) j).pc ≠ (PoleBcol.bcOf sy m0).store →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) j) := by
  have hBc := (PoleBcol.frame_bcolF hcK (PoleNear.nCheck_b hcN) Fr hs0 h0 hn hB).1
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨hP 0 (fun j h => absurd h (Nat.not_lt_zero _)) (fun j h => absurd h (Nat.not_lt_zero _)), fun j h => absurd h (Nat.not_lt_zero _)⟩
  | succ d ih =>
    intro hx
    obtain ⟨hUd, hNd⟩ := ih (fun j hj => hx j (by omega))
    have hN' : ∀ j, j < d + 1 → (trace (Fr.all n) (Fr.inp n) j).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) j).pc ≠ (PoleBcol.bcOf sy m0).store →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) j) := by
      intro j hj hf hpc
      rcases Nat.lt_or_ge j d with h | h
      · exact hNd j h hf hpc
      · have e : j = d := by omega
        rw [e] at hf hpc ⊢
        exact hN d hf hpc (fun _ _ => hUd)
    refine ⟨hP (d + 1) hx (fun j hj hpc i hi => ?_), hN'⟩
    have hpc' : (trace (Fr.all n) (Fr.inp n) j).pc = (PoleBcol.bcOf sy m0).store := hpc
    exact (hBc j (fun j' hj' hf hp => hN' j' (by omega) hf hp) hpc').2.2.2 i (PoleUpd.dCheck_sv (PoleNear.nCheck_d hcN) i hi)

/-- **`joint_frameP` with the walk of `PoleUpd`** (round 45's `joint_frame`): the step of `InvU` from `PoleUpd.upd_frames`, with `KeepA` at every instruction
before the frame's first store of the routine, the mode or the task by its address (`hA`) -/
theorem joint_frame (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    {n : Nat} (hn : n < Fr.ix g) (hS : PoleOffset.InvS sy m0 (Fr.all n)) (hU : InvU sy m0 (Fr.all n)) (hB : BInv (PoleBcol.bcOf sy m0) (Fr.all n))
    (hA : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hN : ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st → (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      InvU sy m0 (trace (Fr.all n) (Fr.inp n) d) ∧
      ∀ j, j < d → (trace (Fr.all n) (Fr.inp n) j).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) j).pc ≠ (PoleBcol.bcOf sy m0).store →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) j) := by
  have hU1 := ((PoleUpd.upd_frames hcK (PoleNear.nCheck_d hcN) Fr hs0 h0 hkb) n hn hS).1 hU
  exact joint_frameP hcK hcN Fr hs0 h0 hn hB (fun d hx hp => hU1 d hx fun j hj => PoleUpd.keepV_of_A (hA j fun j' hj' => hx j' (by omega)) (hp j hj)) hN

/-- round 46: **`joint_frameP` with the walk of `PoleEnemy`**, on a frame that also starts with `PoleEnemy.InvC`: the step of `InvU` from
`PoleEnemy.inv_frameA`, with `PoleEnemy.KeepA2` (`KeepA` only at the stores of `PoleEnemy.resAt`, `hA`) and `PoleEnemy.SlotsOK` (`hSl`) at every instruction
before the frame's first store of the routine, the mode or the task by its address -/
theorem joint_frameC (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    {n : Nat} (hn : n < Fr.ix g) (hS : PoleOffset.InvS sy m0 (Fr.all n)) (hC : PoleEnemy.InvC sy m0 (Fr.all n)) (hU : InvU sy m0 (Fr.all n))
    (hB : BInv (PoleBcol.bcOf sy m0) (Fr.all n))
    (hA : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → PoleEnemy.KeepA2 sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hSl : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → PoleEnemy.SlotsOK sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hN : ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st → (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      InvU sy m0 (trace (Fr.all n) (Fr.inp n) d) ∧
      ∀ j, j < d → (trace (Fr.all n) (Fr.inp n) j).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) j).pc ≠ (PoleBcol.bcOf sy m0).store →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) j) := by
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  have hW := PoleEnemy.inv_frameA (m := Fr.all n) (i := Fr.inp n) (PoleNear.nCheck_a hcN) a1 hS hC (fun j _ => Fr.cleanE n hn j) (fun j _ => hkb n hn j) hU
  exact joint_frameP hcK hcN Fr hs0 h0 hn hB (fun d hx hp => hW d hx (fun j hj => PoleEnemy.keepV2_of_A2 (hA j fun j' hj' => hx j' (by omega)) (hp j hj))
    (fun j hj => hSl j fun j' hj' => hx j' (by omega))) hN

/-- round 46: **`joint_frame` from the narrowed field**: `KeepA` where `AskA` holds (`hA`) and `PoleEnemy.SlotsOK` (`hSl`) at every instruction before the
frame's first store of the routine, the mode or the task by its address. On a frame that starts with `PoleEnemy.InvC` by `joint_frameC`, on the others by
`joint_frame` (there `AskA` holds everywhere) -/
theorem joint_frameF (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    {n : Nat} (hn : n < Fr.ix g) (hS : PoleOffset.InvS sy m0 (Fr.all n)) (hU : InvU sy m0 (Fr.all n)) (hB : BInv (PoleBcol.bcOf sy m0) (Fr.all n))
    (hA : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → AskA sy m0 (Fr.all n) (Fr.inp n) k →
      KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hSl : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → PoleEnemy.SlotsOK sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hN : ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st → (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ d, (∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      InvU sy m0 (trace (Fr.all n) (Fr.inp n) d) ∧
      ∀ j, j < d → (trace (Fr.all n) (Fr.inp n) j).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) j).pc ≠ (PoleBcol.bcOf sy m0).store →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) j) := by
  by_cases hC : PoleEnemy.InvC sy m0 (Fr.all n)
  · exact joint_frameC hcK hcN Fr hs0 h0 hkb hn hS hC hU hB (fun k hx => keepA2_of_ask (hA k hx)) hSl hN
  · exact joint_frame hcK hcN Fr hs0 h0 hkb hn hS hU hB (fun k hx => hA k hx (askA_of_not hC)) hN

/-- **`hN` of `joint_frame` from the field `bKeep` away from the updater's store** (`hb3`; `bNoW_I`) -/
theorem jointN (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hb3 : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k →
      ¬ ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
        ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    {n : Nat} (hn : n < Fr.ix g) :
    ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st → (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
        InvU sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) :=
  fun k hf hpc hI => bNoW_I hcK hcN Fr hs0 h0 hkb hrB hcb hrd hb3 hn k hf hpc hI

/-! ## The frames up to the touch's frame -/

/-- **Every frame up to the touch's frame starts with `InvU` and `BInv`**, from both at control (`hU0`, `hI0`), `PoleOffset.InvS` at every frame's start
(`hS`), `KeepA` on the instructions before each frame's first store of the routine, the mode or the task by its address (`hA`), and the field `bKeep` away
from the updater's store on frames that start with `InvS`, before that store (`hb3`): no frame before the touch's frame has such a store
(`FrameKeep.Frames.noStore`), so `joint_frame` covers the whole frame, and each one ends with both (`PoleBcol.frame_bcolF`) -/
theorem joint_frames (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hb3 : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k →
      ¬ ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
        ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hS : ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n))
    (hA : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      AskA sy m0 (Fr.all n) (Fr.inp n) k → KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hSl : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleEnemy.SlotsOK sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hU0 : InvU sy m0 (seq 0)) (hI0 : BInv (PoleBcol.bcOf sy m0) (seq 0)) :
    ∀ n, n < Fr.ix g → InvU sy m0 (Fr.all n) ∧ BInv (PoleBcol.bcOf sy m0) (Fr.all n) := by
  have e0 : seq 0 = Fr.all 0 := by rw [Fr.at_ix 0 (Nat.zero_le _), Fr.ix0]
  intro n
  induction n with
  | zero => exact fun _ => ⟨e0 ▸ hU0, e0 ▸ hI0⟩
  | succ n ih =>
    intro hn
    have hn' : n < Fr.ix g := by omega
    obtain ⟨hU, hB⟩ := ih hn'
    have hx : ∀ d, ∀ j, j < d → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false := fun _ j _ => Fr.noStore n hn j
    have J := joint_frameF hcK hcN Fr hs0 h0 hkb hn' (hS n hn') hU hB (hA n hn') (hSl n hn') (jointN hcK hcN Fr hs0 h0 hkb hrB hcb hrd hb3 hn')
    have hall : ∀ j, (trace (Fr.all n) (Fr.inp n) j).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) j).pc ≠ (PoleBcol.bcOf sy m0).store →
        NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) j) :=
      fun j hf hpc => (J (j + 1) (hx (j + 1))).2 j (Nat.lt_succ_self j) hf hpc
    rw [Fr.next n]
    refine ⟨?_, (PoleBcol.frame_bcolF hcK (PoleNear.nCheck_b hcN) Fr hs0 h0 hn' hB).2 hall⟩
    rw [PipeEntryRule.frame_trace]
    exact (J _ (hx _)).1

/-- **`InvU` at each instruction up to the touch's frame**, up to the frame's first store of the routine, the mode or the task by its address, from the same
(`joint_frames`, `joint_frame`). Unlike round 44's `PoleUpd.invU_allA` it does not use the field `bKeep` at the updater's store -/
theorem invU_run (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hb3 : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k →
      ¬ ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
        ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hS : ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n))
    (hA : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      AskA sy m0 (Fr.all n) (Fr.inp n) k → KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hSl : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleEnemy.SlotsOK sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hU0 : InvU sy m0 (seq 0)) (hI0 : BInv (PoleBcol.bcOf sy m0) (seq 0)) :
    ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → InvU sy m0 (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn k hx
  have H := joint_frames hcK hcN Fr hs0 h0 hkb hrB hcb hrd hb3 hS hA hSl hU0 hI0 n hn
  exact (joint_frameF hcK hcN Fr hs0 h0 hkb hn (hS n hn) H.1 H.2 (hA n hn) (hSl n hn) (jointN hcK hcN Fr hs0 h0 hkb hrB hcb hrd hb3 hn) k hx).1

/-- **On every frame up to the touch's frame `AskedU` does not hold at the updater's store**, on a frame that starts with `InvS`, before the frame's first store
of the routine, the mode or the task by its address: every frame starts with `InvU` and `BInv` (`joint_frames`). So with the field `bKeep` away from those
places (`hb3`), `KeepA` (`hA`) and `InvU` and `BInv` at control, the field asks nothing at the updater's store there -/
theorem askedU_none (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hb3 : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k →
      ¬ ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
        ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hS : ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n))
    (hA : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      AskA sy m0 (Fr.all n) (Fr.inp n) k → KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hSl : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleEnemy.SlotsOK sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hU0 : InvU sy m0 (seq 0)) (hI0 : BInv (PoleBcol.bcOf sy m0) (seq 0)) :
    ∀ n, n < Fr.ix g → ∀ k, (trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st →
      (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → ¬ AskedU sy m0 (Fr.all n) (Fr.inp n) k :=
  fun n hn _ h1 h3 hA' => hA' h1 (hS n hn) h3 (joint_frames hcK hcN Fr hs0 h0 hkb hrB hcb hrd hb3 hS hA hSl hU0 hI0 n hn)

/-! ## `PoleJoin.Run.bNoW` from the narrowed field -/

/-- **On each frame up to the touch's frame, no store through an index or a pointer but the parser's store writes `B`**, from the field `bKeep` asked only where
`AskedU` holds (`hbU`) and `KeepA` before each frame's first store of the routine, the mode or the task by its address (`hA`): on a frame that starts with
`InvS`, `InvU` and `BInv`, at the updater's store before that store, `joint_frame` gives `InvU` there (with `hbU` away from it); elsewhere `AskedU` holds where
`bNoW_at` asks the field -/
theorem bNoW_of (hcK : FrameKeep.keepCheckOf sy m0 = true) (hcN : PoleNear.nCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq)
    (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hcb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleTileWalk.BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleCoin.ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hA : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      AskA sy m0 (Fr.all n) (Fr.inp n) k → KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hSl : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleEnemy.SlotsOK sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hbU : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k → AskedU sy m0 (Fr.all n) (Fr.inp n) k →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  have hb3 : ∀ n, n < Fr.ix g → ∀ k, PoleUpd.ResidU sy m0 (Fr.all n) (Fr.inp n) k →
      ¬ ((trace (Fr.all n) (Fr.inp n) k).pc = (PoleUpd.upOf sy m0).st ∧ PoleOffset.InvS sy m0 (Fr.all n) ∧
        ∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleErase.Asked sy m0 (Fr.all n) (Fr.inp n) k → BcR (PoleBcol.bcOf sy m0) (trace (Fr.all n) (Fr.inp n) k) :=
    fun n hn k hu hq ha => hbU n hn k hu (fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq) ha
  intro n hn k hf hpc
  by_cases hq : PoleOffset.InvS sy m0 (Fr.all n) ∧ InvU sy m0 (Fr.all n) ∧ BInv (PoleBcol.bcOf sy m0) (Fr.all n)
  · obtain ⟨hS, hU, hB⟩ := hq
    have hN := jointN hcK hcN Fr hs0 h0 hkb hrB hcb hrd hb3 hn
    exact hN k hf hpc (fun _ hx => (joint_frameF hcK hcN Fr hs0 h0 hkb hn hS hU hB (hA n hn) (hSl n hn) hN k hx).1)
  · refine bNoW_at hcK hcN Fr hs0 h0 hkb hrB hcb hrd hn k (fun hu ha => hbU n hn k hu (fun _ h2 _ h45 => hq ⟨h2, h45.1, h45.2⟩) ha) hf hpc

end Smbrta.PoleUpdRun
