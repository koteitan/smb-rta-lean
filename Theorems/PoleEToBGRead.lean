import Theorems.PoleEToBG

/-!
# Above ground: `HandleEToBGCollision`'s store into the block buffers misses `B` at every row

When an enemy stands on a block that was just bumped from below, `HandleEToBGCollision` stores the blank metatile into the block buffers through the
pointer of the enemy's block (`STA (zp),Y`). Round 48 (`PoleEToBG`) proved that the store misses the block buffer's column `B` on a frame that starts with
`PoleOffset.InvS`, before the frame's first store of the routine, the mode or the task by its address, except where `Y` is the row of `B` in the second
block buffer (`PoleEToBG.RowB`); there the field `PoleJoin.Run.bKeep` stayed asked.

The code excludes that row in a second way: the store runs only when the metatile that `BlockBufferCollision` read through the same pointer and the same row
(`LDA (zp),Y`, the instruction `PoleUpd.UP.rd`) is the blank metatile of a bumped block. If the store's target were `B`, that read would read `B`
(`BlockBufferColumnPos`), which is below 32 (`PoleBcol.BInv` at each frame's start), and the blank metatile is not.

The walk of `PoleUpd` does not follow `B` (it is not among the bytes that its guard protects, and protecting it would ask what is to be proved). So round 49
adds a one-state field, `PoleJoin.Run.rdB` (`PoleUpd.RdB`): at the read, where `Y` is the row of `B` in the second block buffer, `B` is below 32. With it a
second walk of the whole frame (`PoleUpd.rCheck`, now a part of `PoleUpd.dCheck`; the round 48 walk stays as it was):
* at the read, when `Y` is known to be the row of `B`, `B`'s byte gets its top three bits known to be 0 (`PoleUpd.refB`), and the pointer's low byte is split
  into three pieces: below, at and above the low byte of the second block buffer (`PoleUpd.spR`, `PoleUpd.piecesP`). The split covers every machine with
  `RdB` (`PoleUpd.cov_spR`, a `SideAcross.CovH`). In the piece whose target is `B`, the read gives a byte below 32, and the comparison with the blank metatile
  is decided: the store is not reached;
* from the call of `ChkUnderEnemy` in the enemy's code (`PoleUpd.UP.rgLo`) to the store (`PoleUpd.inRg`), the walk's table key also holds what the state
  knows of the row byte, and, where that row may be the row of `B`, the piece of the pointer's low byte (`PoleUpd.keyR`, `PoleUpd.pieceOf`), so that the
  three pieces are not joined;
* at the store it asks `PoleNear.missT` of `B`, at every row (`PoleUpd.okR`), and nothing elsewhere.

So, with `RdB` up to each frame's first store of the routine, the mode or the task by its address, the store does not write `B` on those frames at every row
(`e_all`, from `PoleUpd.e_framesR`), and `PoleUpd.ResidU` no longer holds at the store on those frames (`not_asked`). `PoleUpd.ResidU` asks no more than
round 48's (`residU_48`); it asks less exactly at the store where `Y` is the row of `B` (`residU48_e`). `PoleUpdRun.bNoW_at` uses `e_framesR` there, so
`rdB` is asked by the theorems that use `bNoW_at` (`PoleUpdRun.joint_frames`, `PoleUpdRun.bNoW_of`), and not by `PoleUpd.upd_frames` or `PoleEToBG`.

There is no game data in this file. Page: `1-1/f-6-17-32-PoleEToBGRead.md`.
-/

namespace Smbrta.PoleEToBGRead

open PipeEntryRule (trace)
open PoleBcol (NoW)
open PoleUpd (upOf)

variable {sy : Syms} {m0 : Machine}

/-- **On every frame up to the touch's frame that starts with `PoleOffset.InvS`, at `HandleEToBGCollision`'s store before the frame's first store of the
routine, the mode or the task by its address, the store does not write `B`**, at every row. `hcK` is the check of the walk of `FrameKeep`, `hc` the check of
`PoleUpd`, `hkb` the field `keepB`, `hrB` the field `rdB` -/
theorem e_all {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : PoleUpd.dCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hrB : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      PoleUpd.RdB sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n) → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc = (upOf sy m0).eSt →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k) :=
  PoleUpd.e_framesR hcK hc Fr hs0 h0 hkb hrB

/-- **`PoleUpd.ResidU` does not hold at `HandleEToBGCollision`'s store on a frame that starts with `PoleOffset.InvS`, before the frame's first store of the
routine, the mode or the task by its address**: there the field `bKeep` is not asked, at any row -/
theorem not_asked {M : Machine} {i : UInt8} {k : Nat} (h : PoleUpd.ResidU sy m0 M i k)
    (he : (trace M i k).pc = (upOf sy m0).eSt) (hS : PoleOffset.InvS sy m0 M) (hx : ∀ j, j < k → FrameKeep.CtlStore sy (trace M i j) = false) : False := by
  rcases h.2 with e | e | e | ⟨j, hj, e⟩
  · exact e.2.2 he
  · exact e hS
  · exact e.2.1 he
  · rw [hx j hj] at e
    cases e

/-- **Round 48's `PoleUpd.ResidU`**: round 49's and, at `HandleEToBGCollision`'s store, where `Y` is the row of `B` in the second block buffer -/
def ResidU48 (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  PoleHead.ResidH sy m0 M i k ∧
    (((trace M i k).pc ≠ (upOf sy m0).st ∧ (trace M i k).pc ≠ (upOf sy m0).vSt ∧ (trace M i k).pc ≠ (upOf sy m0).eSt) ∨ ¬ PoleOffset.InvS sy m0 M ∨
      ((trace M i k).pc ≠ (upOf sy m0).vSt ∧ (trace M i k).pc ≠ (upOf sy m0).eSt ∧ ¬ PoleUpd.InvU sy m0 (trace M i k)) ∨
      ((trace M i k).pc = (upOf sy m0).eSt ∧ (trace M i k).y.toNat = (upOf sy m0).rowB) ∨ ∃ j, j < k ∧ FrameKeep.CtlStore sy (trace M i j) = true)

/-- **Round 49's `PoleUpd.ResidU` asks no more than round 48's** -/
theorem residU_48 {M : Machine} {i : UInt8} {k : Nat} (h : PoleUpd.ResidU sy m0 M i k) : ResidU48 sy m0 M i k := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

/-- **At `HandleEToBGCollision`'s store, round 48's `ResidU` holds without round 49's only where `Y` is the row of `B`** -/
theorem residU48_e {M : Machine} {i : UInt8} {k : Nat} (h : ResidU48 sy m0 M i k) (hn : ¬ PoleUpd.ResidU sy m0 M i k) :
    PoleEToBG.RowB sy m0 (trace M i k) := by
  rcases h.2 with e | e | e | e | e
  · exact absurd ⟨h.1, Or.inl e⟩ hn
  · exact absurd ⟨h.1, Or.inr (Or.inl e)⟩ hn
  · exact absurd ⟨h.1, Or.inr (Or.inr (Or.inl e))⟩ hn
  · exact e
  · exact absurd ⟨h.1, Or.inr (Or.inr (Or.inr e))⟩ hn

end Smbrta.PoleEToBGRead
