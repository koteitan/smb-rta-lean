import Theorems.PoleStair

/-!
# Above ground: the block buffer's column after the touch's store of the routine

Round 36 (`PoleNear`) asked the field `PoleJoin.Run.bKeep` (a store through an index or a pointer does not write the block buffer's column `B`) at two kinds of
place: at a store through a pointer but the area parser's store of a column (`PoleNear.ResidB`), and on the touch's frame at each instruction after its first
store of the routine, the mode or the task by its address. Its walk stops at such a store (the cut of `FrameKeep`: no frame before the touch's frame has one,
`keep.noStore`), so it says nothing after it.

Here the walk is round 36's with no cut and with the test of `B` only (`okU`): the walk goes on after a store of the routine, the mode or the task to the frame's
end. It proves the field's condition at every instruction of every frame up to the touch's frame but at `ResidB` (`uncut_frame`, `uncut_frames`). So `bKeep` is
asked only at `ResidB`.

After a store of the routine the rest of the frame runs with the routine's new value, so the table holds the states of the rest of the frame once for each such
value: it is about five times round 36's.

The search that makes the table is no part of the proof (`PoleNear.searchN` with no cut); the check is `uCheck`. From this round `PoleNear.nCheck` is the check
of `PoleStair` and this one, defined here. There is no game data in this file. Page: `1-1/f-6-17-22-PoleUncut.md`.
-/

namespace Smbrta.PoleUncut

open TaintRun (AS Env Sim AB aRows AM Cov)
open PipeEntryRule (trace)
open PipeWrites (knownOf opAt)
open FrameKeep (CleanK storesTo)
open PoleBcol (NoW)

variable {sy : Syms}

/-- **What the walk asks at a state**: nothing at the parser's store of a column; elsewhere `PoleNear.missT` for `B`, or a place of `PoleNear.residB` -/
def okU (P : PoleNear.NearP) (E : Env) (A : AS) : Bool := A.pc == P.store || PoleNear.missT P.bI E A || PoleNear.residB P A.pc (SideRange.opA E A)

/-- **The walk's table**: round 36's search (`PoleNear.searchN`) with no cut and the test `okU` -/
def cfgU (sy : Syms) (m0 : Machine) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := FrameKeep.guardE sy m0
  let E := PipeEntryRule.envOf m0
  let P := PoleNear.nearOf sy m0
  let key := PoleNear.keyN sy (PoleNear.shufE sy m0) S G
  let q := FrameKeep.tableOfKW key (PoleNear.searchN sy m0 [] (okU P E)).X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := SideLoop.spL sy E, ok := okU P E }

/-- **The check on the ROM**: the walk with no cut from every piece of every state of the table and from the two states of a frame's start -/
def uCheck (sy : Syms) (m0 : Machine) : Bool :=
  let C := cfgU sy m0
  let G := FrameKeep.guardE sy m0
  SideRange.tableOK C [] FrameKeep.fuelK && SideRange.walkR C [] FrameKeep.fuelK (FrameKeep.startK G [] false) &&
    SideRange.walkR C [] FrameKeep.fuelK (FrameKeep.startK G [] true)

/-- the search's failures and the table's size, for a program (no part of the proof) -/
def uFails (sy : Syms) (m0 : Machine) : Nat × List (Nat × Nat) × Nat :=
  let R := PoleNear.searchN sy m0 [] (okU (PoleNear.nearOf sy m0) (PipeEntryRule.envOf m0))
  (R.X.fails, R.X.failPcs.toList, R.X.done.size)

theorem storesTo_nil (prg : ByteArray) (mask pc : UInt16) : storesTo [] prg mask pc = false := by
  unfold storesTo
  simp

section Frames
variable {m0 : Machine}

/-- **One frame in control**: each instruction of the frame, also after a store of the routine, the mode or the task, but the parser's store of a column
writes `B` through an index or a pointer only at a place of `ResidB`. `hc` is the check on the ROM; `hcl` is `CleanK` of `FrameKeep.guardE` on the
instructions of the frame (the field `keep.cleanE`) -/
theorem uncut_frame (hc : uCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j)) :
    ∀ k, (trace m i k).frame = m.frame → (trace m i k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ¬ PoleNear.ResidB sy m0 (trace m i k) → NoW (PoleBcol.bcOf sy m0).bI (trace m i k) := by
  intro k hf hpc hr
  simp only [uCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨ht, hw0⟩, hw1⟩ := hc
  obtain ⟨b, hs⟩ := FrameKeep.sim_startK (W := []) (E := PipeEntryRule.envOf m0) rfl (PoleNear.start_E h0) (fun _ h => by cases h)
  have hs0 : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (FrameKeep.startK (FrameKeep.guardE sy m0) [] b) (trace m i 0) :=
    { hs with pad := TaintRun.mem_top _ }
  have hw : SideRange.walkR (cfgU sy m0) [] FrameKeep.fuelK (FrameKeep.startK (FrameKeep.guardE sy m0) [] b) = true := by
    cases b with
    | false => exact hw0
    | true => exact hw1
  obtain ⟨B, hsB0, hok⟩ := PoleNear.ok_prefix (C := cfgU sy m0) (SideLoop.cov_spL sy) ht rfl rfl hw hs0 hcl k
    (fun j _ => storesTo_nil _ _ _) hf
  have hsB : Sim (PipeEntryRule.envOf m0) (m.frame, 2) B (trace m i k) := hsB0
  have hB : B.pc ≠ (PoleBcol.bcOf sy m0).store := by rw [← hsB.pc]; exact hpc
  have hop : SideRange.opA (PipeEntryRule.envOf m0) B = opAt (trace m i k) := by
    unfold PipeWrites.opAt SideRange.opA; rw [hsB.prg, hsB.mask, hsB.pc]
  have hok' : okU (PoleNear.nearOf sy m0) (PipeEntryRule.envOf m0) B = true := hok
  simp only [okU, Bool.or_eq_true, beq_iff_eq] at hok'
  rcases hok' with (h | h) | h
  · exact absurd h hB
  · exact PoleNear.noW_of_missT hsB h
  · exact absurd (show PoleNear.residB (PoleNear.nearOf sy m0) (trace m i k).pc (opAt (trace m i k)) = true by rw [hsB.pc, ← hop]; exact h) hr

/-- **On every frame up to the touch's frame**, at each instruction of the frame, also after a store of the routine, the mode or the task: no store through an
index or a pointer but the parser's store of a column writes `B` but at a place of `ResidB`. `hcK` is the check of the walk of `FrameKeep` (every frame starts
in control), `hc` the check of this file -/
theorem uncut_frames {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : uCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0)) :
    ∀ n, n < Fr.ix g → ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ¬ PoleNear.ResidB sy m0 (trace (Fr.all n) (Fr.inp n) k) → NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  exact uncut_frame hc a1 (fun j _ => Fr.cleanE n hn j)

end Frames

end Smbrta.PoleUncut

namespace Smbrta.PoleNear

variable {sy : Syms}

/-- **The check of `PoleNear` from round 38**: the walk of `PoleStair` (`PoleStair.sCheck`, for the control byte) and the walk with no cut
(`PoleUncut.uCheck`, for `B`). In round 37 it was round 36's walk (`nCheckN`) and `PoleOffset.oCheck` -/
def nCheck (sy : Syms) (m0 : Machine) : Bool := PoleStair.sCheck sy m0 && PoleUncut.uCheck sy m0

theorem nCheck_s {m0 : Machine} (h : nCheck sy m0 = true) : PoleStair.sCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.1

theorem nCheck_u {m0 : Machine} (h : nCheck sy m0 = true) : PoleUncut.uCheck sy m0 = true := by
  simp only [nCheck, Bool.and_eq_true] at h
  exact h.2

end Smbrta.PoleNear
