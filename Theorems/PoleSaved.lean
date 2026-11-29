import Theorems.PoleUpd

/-!
# Above ground: the block objects' saved rows and low bytes, asked only at the stores through an absolute address and an index

Round 43 (`PoleUpd`) proved that the block objects' saved rows and low bytes keep their allowed values (`PoleUpd.InvU`) from frame to frame, if no store through
an index or a pointer but the head's two saves writes them (`PoleUpd.KeepU`, asked of each instruction). Its walk did not test those stores at all.

Round 44: the walk of `PoleUpd` tests them (`PoleUpd.okW`): at a store through a pointer it asks that every target that the state allows misses each saved
byte (`PoleNear.missT`). That settles the stores through a pointer whose high byte the walk knows (the coin's erase `ErACM`, the vine's store, the enemies'
collision with a block): their targets are in the block buffers. What is left is asked of the machine (`PoleUpd.KeepV`): the stores through an absolute address
and an index, and the area parser's store of a column. At the parser's store the walk of `PoleBcol` knows the target (it follows the block buffer's column
`B`), and it now also asks that the target is not a saved byte (`PoleBcol.missS`, the bytes `PoleBcol.Bc.sv`; `PoleBcol.frames_bcol`). So only `KeepA` is
left: a store through an absolute address and an index that `PoleKeepFar.farStore` does not settle and that is not one of the head's two saves writes no saved
byte (`invU_allA`).

What the walk does not know at the stores of `KeepA` (measured with `pole-keep saved probe`, the walk with no place left out: 449 failures at 18 such stores):
the index of the stores into the two screen buffers is the buffer's offset, a byte that lives across frames (the screen update at the frame's start empties only
the buffer that it draws); the index of the stores into the enemies' tables is the object's slot, which the walk joins over the callers of the routines that the
player and the enemies share.

There is no game data in this file. Page: `1-1/f-6-17-27-PoleSaved.md`.
-/

namespace Smbrta.PoleUpd

open PipeEntryRule (trace)
open PipeWrites (wTarget opAt)
open PoleBcol (NoW)

variable {sy : Syms}

/-- round 44: **`KeepU` asked only at the stores through an absolute address and an index** (not proved): such a store that `PoleKeepFar.farStore` does not
settle and that is not one of the head's two saves writes no saved byte -/
def KeepA (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  PoleKeepFar.farStore (uI (upOf sy m0)) m = false → m.pc ∉ saves (upOf sy m0) → PushTimer.absWOps.contains (opAt m) = true →
    ∀ t, wTarget (opAt m) m = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ uI (upOf sy m0)

/-- `KeepA` asks less than `KeepV` -/
theorem keepA_of_V {m0 m : Machine} (h : KeepV sy m0 m) : KeepA sy m0 m := fun hf hs ha => h hf hs (by unfold resV; rw [ha]; rfl)

/-- **`KeepV` from `KeepA`** and, at the parser's store of a column, no store through an index or a pointer to a saved byte -/
theorem keepV_of_A {m0 m : Machine} (h : KeepA sy m0 m) (hp : m.pc = (upOf sy m0).H.near.store → ∀ i ∈ uI (upOf sy m0), NoW i m) : KeepV sy m0 m := by
  intro hf hs hr t ht hlt hm
  simp only [resV, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with hr | hr
  · exact h hf hs hr t ht hlt hm
  · exact hp hr _ hm t ht hlt rfl

/-- **`InvU` at each instruction up to the touch's frame, up to the frame's first store of the routine, the mode or the task by its address**, from `InvU` at
control (`hU0`), `PoleOffset.InvS` at every frame's start (`hS`), the field `keepB` (`hkb`) and `KeepA` on each instruction (`hK`): `PoleUpd.invU_all`, with
`KeepV` at the parser's store from the walk of `PoleBcol` (`hcB`, `BInv` at control `hI0`, and no store through an index or a pointer to `B` away from the
parser's store, `hct`) -/
theorem invU_allA {m0 : Machine} {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true)
    (hc : dCheck sy m0 = true) (hcB : PoleBcol.bcolCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0))
    (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0)) (hI0 : PoleBcol.BInv (PoleBcol.bcOf sy m0) (seq 0))
    (hct : ∀ n, n < Fr.ix g → ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      NoW (PoleBcol.bcOf sy m0).bI (trace (Fr.all n) (Fr.inp n) k))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hS : ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n)) (hK : ∀ n, n < Fr.ix g → ∀ k, KeepA sy m0 (trace (Fr.all n) (Fr.inp n) k))
    (hU0 : InvU sy m0 (seq 0)) :
    ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → InvU sy m0 (trace (Fr.all n) (Fr.inp n) k) := by
  have hV : ∀ n, n < Fr.ix g → ∀ k, KeepV sy m0 (trace (Fr.all n) (Fr.inp n) k) := by
    intro n hn k
    refine keepV_of_A (hK n hn k) fun hpc i hi => ?_
    have hpc' : (trace (Fr.all n) (Fr.inp n) k).pc = (PoleBcol.bcOf sy m0).store := hpc
    exact ((PoleBcol.frames_bcol hcK hcB Fr hs0 h0 hI0 hct n hn).2 k hpc').2.2.2 i (dCheck_sv hc i hi)
  exact invU_all hcK hc Fr hs0 h0 hkb hS hV hU0

end Smbrta.PoleUpd
