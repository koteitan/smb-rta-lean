import Theorems.PoleUpdRun

/-!
# Above ground: `HandleEToBGCollision`'s store into the block buffers misses `B` where its row is not the row of `B`

When an enemy stands on a block that was just bumped from below, `HandleEToBGCollision` stores the blank metatile into the block buffers through the
pointer of the enemy's block (`STA (zp),Y`; the pointer from `GetBlockBufferAddr`, the row `Y` from `BlockBufferCollision`). Up to round 46 the field
`PoleJoin.Run.bKeep` (a store through an index or a pointer does not write the block buffer's column `B`) was asked at this store on every frame.

Round 48 changes the walk of `PoleUpd` (no new field):
* at the instruction before the store (its `LDA #`, `PoleUpd.UP.eLd`) the walk splits `Y` into its values (`PoleUpd.spE`, `PoleUpd.cov_spE`);
* the walk's table key also holds what the state knows of bit 7 of the pointer's low byte (`PoleUpd.keyU`), so that a pointer into the first block buffer
  and one into the second are not joined;
* at the store the walk asks `PoleNear.missT` of `B`, or that `Y` is known to be the row of `B` in the second block buffer (`PoleUpd.rowOn`).

The check `PoleUpd.dCheck` holds on the ROM. So on a frame that starts with `PoleOffset.InvS`, before the frame's first store of the routine, the mode or the
task by its address, the store does not write `B` when `Y` is not that row (`e_frames`). The field `bKeep` is asked at the store on such frames only where `Y`
is that row (`asked_e`, from `PoleUpd.ResidU`); everywhere else it asks what round 46's asked (`residU_le`).

Not proved: that `Y` is never that row at the store. The code's test in `SubtEnemyYPos` (the enemy's height plus a constant, compared with a constant)
excludes it before `BlockBufferCollision` computes the row from the same height byte, but the walk does not follow the height byte through that addition.
Measured: the store did not run on any measured frame (the TAS movie and random runs on 1-1).

There is no game data in this file. Page: `1-1/f-6-17-31-PoleEToBG.md`.
-/

namespace Smbrta.PoleEToBG

open PipeEntryRule (trace)
open PoleBcol (NoW)
open PoleUpd (upOf)

variable {sy : Syms} {m0 : Machine}

/-- **The place where `bKeep` stays asked at `HandleEToBGCollision`'s store** (one state): the machine is at that store and `Y` is the row of `B` in the
second block buffer -/
def RowB (sy : Syms) (m0 : Machine) (m : Machine) : Prop := m.pc = (upOf sy m0).eSt ∧ m.y.toNat = (upOf sy m0).rowB

/-- **On every frame up to the touch's frame that starts with `PoleOffset.InvS`, at `HandleEToBGCollision`'s store before the frame's first store of the
routine, the mode or the task by its address, with `Y` not the row of `B`, the store does not write `B`**. `hcK` is the check of the walk of `FrameKeep`,
`hc` the check of `PoleUpd`, `hkb` the field `keepB` -/
theorem e_frames {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : PoleUpd.dCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n) → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc = (upOf sy m0).eSt →
      ¬ RowB sy m0 (trace (Fr.all n) (Fr.inp n) k) → NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn hS k hx hf he hy
  obtain ⟨e1, _, _, _, e5⟩ := PoleUpd.dCheck_e hc
  have hr : PoleUpd.residU (upOf sy m0) (trace (Fr.all n) (Fr.inp n) k).pc (PipeWrites.opAt (trace (Fr.all n) (Fr.inp n) k)) = false := by
    rw [he]; simp [PoleUpd.residU]
  exact (PoleUpd.upd_frames hcK hc Fr hs0 h0 hkb n hn hS).2 k hx hf (by rw [he]; exact e5) hr (Or.inl (by rw [he]; exact e1))
    (Or.inr fun h => hy ⟨he, h⟩)

/-- **Where `PoleUpd.ResidU` holds at `HandleEToBGCollision`'s store on a frame that starts with `PoleOffset.InvS`, before the frame's first store of the
routine, the mode or the task by its address, `Y` is the row of `B`**: there the field `bKeep` is asked only at `RowB` (round 49: `ResidU` never holds there,
`PoleEToBGRead.not_asked`, so this holds with nothing left) -/
theorem asked_e {M : Machine} {i : UInt8} {k : Nat} (h : PoleUpd.ResidU sy m0 M i k)
    (he : (trace M i k).pc = (upOf sy m0).eSt) (hS : PoleOffset.InvS sy m0 M) (hx : ∀ j, j < k → FrameKeep.CtlStore sy (trace M i j) = false) :
    RowB sy m0 (trace M i k) := by
  rcases h.2 with e | e | e | ⟨j, hj, e⟩
  · exact absurd he e.2.2
  · exact absurd hS e
  · exact absurd he e.2.1
  · rw [hx j hj] at e
    cases e

/-- **Round 48's `PoleUpd.ResidU` asks no more than round 46's** (from the check: `HandleEToBGCollision`'s store is neither the updater's store nor the
vine's) -/
theorem residU_le (hc : PoleUpd.dCheck sy m0 = true) {M : Machine} {i : UInt8} {k : Nat} (h : PoleUpd.ResidU sy m0 M i k) :
    PoleHead.ResidH sy m0 M i k ∧
      (((trace M i k).pc ≠ (upOf sy m0).st ∧ (trace M i k).pc ≠ (upOf sy m0).vSt) ∨ ¬ PoleOffset.InvS sy m0 M ∨
        ((trace M i k).pc ≠ (upOf sy m0).vSt ∧ ¬ PoleUpd.InvU sy m0 (trace M i k)) ∨ ∃ j, j < k ∧ FrameKeep.CtlStore sy (trace M i j) = true) :=
  PoleUpd.residU_46 (PoleUpd.dCheck_e hc).1 (PoleUpd.dCheck_e hc).2.1 h

end Smbrta.PoleEToBG
