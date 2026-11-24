import Theorems.PoleOffset

/-!
# Above ground: the staircase's read of its row table, and the store of `RenderUnderPart`

Round 37 (`PoleOffset`) asked the field `PoleJoin.Run.ctlKeep` (no store through an index or a pointer writes the screen buffers' control byte) at two places
(`PoleOffset.ResidC`): the castle's loop of rows and the first store of `RenderUnderPart`, the routine that draws a column of one metatile down from a row `X`.

The walk there does not know `X` at that store when the staircase calls `RenderUnderPart`. The staircase object reads its start row from a table, at the index
`Y` of its counter of steps (`StaircaseControl`), and that counter lives across frames: the walk of a frame does not know it. Its split (`SideLoop.spL`) takes
`Y` there into all its 256 values, and with one of them the table's read (beyond the table's end) gives the row whose store is the control byte.

The counter starts at the value of the staircase's `LDA #` (`top`) and goes down by one at each column of the staircase. So with a staircase no longer than
its table `Y` is below `top` at the read. That is the one-instruction condition `StairRow`, a new field (`PoleJoin.Run.stairRow`). With it the split takes `Y`
at the read into its values below `top` (`spS`), and the walk proves the field's condition at the store of `RenderUnderPart` too (`stair_frame`,
`stair_frames`). So `ctlKeep` is asked only at the castle's loop (`ResidC`).

`StairRow` is not weaker than the part of `ctlKeep` that it replaces: on a run whose staircase reads out of its table (at an index that does not give the
control byte's row), `ctlKeep` held there and `StairRow` does not. Whether the counter stays below `top` depends on the length of each staircase in the area's
data, which the walk of one frame does not know (the counter is not kept by each frame without it: from 0 a column of the staircase gives 255).

The search that makes the table is no part of the proof (`searchS`); the check is `sCheck`. From this round `PoleNear.nCheck` is this check and that of
`PoleUncut` (in round 37 it was round 36's and `PoleOffset.oCheck`), defined in `PoleUncut`. There is no game data in this file. Page:
`1-1/f-6-17-21-PoleStair.md`.
-/

namespace Smbrta.PoleStair

open TaintRun (AS Env Sim AB aRows AM Cov)
open PipeTransitionAll (go)
open PipeEntryRule (trace nxt)
open PipeWrites (Guard FrameStart wTarget opAt knownOf)
open FrameKeep (CleanK storesTo)
open PoleBcol (NoW)

variable {sy : Syms}

/-! ## The staircase's read, and the condition on it -/

/-- the staircase's read of its row table: the first `LDX abs,Y` of the staircase object -/
def rd (sy : Syms) (m0 : Machine) : UInt16 := PipeEntryRule.findOp m0 sy.StaircaseObject 0xBE 32

/-- the counter's start value: the operand of the first `LDA #` of the staircase object -/
def top (sy : Syms) (m0 : Machine) : Nat := (romByte m0 (PipeEntryRule.findOp m0 sy.StaircaseObject 0xA9 32 + 1)).toNat

/-- **The staircase reads inside its table** (one instruction): at the staircase's read of its row table the index `Y` is below the counter's start value -/
def StairRow (sy : Syms) (m0 : Machine) (m : Machine) : Prop := m.pc = rd sy m0 → m.y.toNat < top sy m0

/-- `StairRow`, for a program -/
def stairRowB (sy : Syms) (m0 : Machine) (m : Machine) : Bool := m.pc != rd sy m0 || decide (m.y.toNat < top sy m0)

theorem stairRow_of_B {m0 m : Machine} (h : stairRowB sy m0 m = true) : StairRow sy m0 m := by
  intro hp
  simp only [stairRowB, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd hp h
  · exact h

/-- **The split of the walk**: at the staircase's read, `Y` into its values below the counter's start value (by `StairRow`); elsewhere `SideLoop.spL` -/
def spS (sy : Syms) (m0 : Machine) (E : Env) (A : AS) : List AS :=
  if A.pc == rd sy m0 then (SideRange.valsIn A.y 0 (top sy m0 - 1)).map fun v => { A with y := AB.known v } else SideLoop.spL sy E A

theorem cov_spS {m0 : Machine} {E : Env} {F : Nat × UInt8} : SideAcross.CovH E F (StairRow sy m0) (spS sy m0 E) := by
  intro A m hH hs
  unfold spS
  split
  · rename_i hc
    have hp : m.pc = rd sy m0 := by rw [hs.pc]; exact beq_iff_eq.1 hc
    have hy : m.y.toNat < top sy m0 := hH hp
    exact ⟨{ A with y := AB.known m.y }, List.mem_map.2 ⟨m.y, SideRange.mem_valsIn hs.y (Nat.zero_le _) (by omega), rfl⟩,
      { hs with y := TaintRun.mem_known_self _ }, rfl⟩
  · exact SideLoop.cov_spL sy A m hs

/-! ## The places where the field stays asked, and the test -/

/-- **The place where the field `ctlKeep` stays asked**, for a program: the castle's loop of rows (from `CRendLoop` to `ChkCFloor`) -/
def residC (sy : Syms) (pc : UInt16) : Bool := decide (sy.CRendLoop ≤ pc) && decide (pc < sy.ChkCFloor)

/-- **The place where the field `ctlKeep` stays asked** -/
def ResidC (sy : Syms) (m : Machine) : Prop := residC sy m.pc = true

/-- the new place is one of round 37's -/
theorem residC_old {m0 : Machine} {m : Machine} (h : ResidC sy m) : PoleOffset.ResidC sy m0 m := by
  unfold ResidC residC at h
  unfold PoleOffset.ResidC PoleOffset.residC
  simp only [Bool.or_eq_true] at h ⊢
  exact Or.inl h

/-- **What the walk asks at a state**: nothing at the area parser's store of a column; elsewhere `PoleNear.missT` for the control byte, or the castle's loop -/
def okS (sy : Syms) (P : PoleNear.NearP) (E : Env) (A : AS) : Bool := A.pc == P.store || PoleNear.missT P.ctlI E A || residC sy A.pc

/-! ## The search and the table: no part of the proof -/

/-- the search of the whole frame from the two states of a frame's start (`PoleOffset.startO`), with `SideRange`'s table, the split `spS`,
`SideAcross.fixP` after each step and the test `ok` -/
def searchS (sy : Syms) (m0 : Machine) (ok : AS → Bool) : SideAcross.St :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let key := PoleNear.keyN sy (PoleNear.shufE sy m0) S G
  let X := [PoleOffset.startO sy m0 false, PoleOffset.startO sy m0 true].foldl (SideRange.routeB S G SideRange.zKeep key) {}
  (SideAcross.searchI S G E key (aRows E).toArray (spS sy m0 E) ok (FrameKeep.ctlI sy) SideRange.zKeep SideRange.zKeep [(PoleOffset.sI sy m0, 0xFE)]
    SideRange.wLim 1000000000 { P := { X } }).1

/-- **The walk's table** -/
def cfgS (sy : Syms) (m0 : Machine) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := PoleOffset.guardO sy m0
  let E := PipeEntryRule.envOf m0
  let P := PoleNear.nearOf sy m0
  let key := PoleNear.keyN sy (PoleNear.shufE sy m0) S G
  let q := FrameKeep.tableOfKW key (searchS sy m0 (okS sy P E)).P.X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spS sy m0 E, ok := okS sy P E }

/-- **The check on the ROM**: the walk (`SideAcross.walkP`) from every piece of every state of the table and from the two states of a frame's start -/
def sCheck (sy : Syms) (m0 : Machine) : Bool :=
  let C := cfgS sy m0
  SideAcross.tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK && SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 false) &&
    SideAcross.walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 true)

/-- the search's failures and the table's size, for a program (no part of the proof) -/
def sFails (sy : Syms) (m0 : Machine) : Nat × List (Nat × Nat) × Nat :=
  let R := (searchS sy m0 (okS sy (PoleNear.nearOf sy m0) (PipeEntryRule.envOf m0))).P
  (R.X.fails, R.X.failPcs.toList, R.X.done.size)

/-! ## The walk up to the first store of the routine, the mode or the task -/

section
variable {C : SideRange.CfgR} {l : List Nat} {Fu : Nat} {F : Nat × UInt8}

/-- **The walk: each instruction of the frame up to the first store of a byte of `l` by its address meets `ok` in a state that covers it** (as
`PoleOffset.ok_prefixP`, for a split that covers the machines that meet `H`; each instruction of the frame meets `H`) -/
theorem ok_prefixH {H : Machine → Prop} (hsp : SideAcross.CovH C.E F H C.sp) (ht : SideAcross.tableOKP C l Fu = true) (hkl : C.kl = C.t.map knownOf)
    (hops : C.ops = (aRows C.E).toArray) {m : Machine} {i : UInt8} {Fu' : Nat} {A : AS} (hw : SideAcross.walkP C l Fu' A = true)
    (hs : Sim C.E F A (trace m i 0)) (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j))
    (hH : ∀ j, (trace m i j).frame = m.frame → H (trace m i j)) :
    ∀ k, (∀ j, j ≤ k → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (trace m i k).frame = m.frame →
      ∃ B, Sim C.E F B (trace m i k) ∧ C.ok B = true := by
  have key : ∀ d, (∀ j, j < d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) →
      (∃ A, SideAcross.LiveP C l F A (trace m i d) ∧ (trace m i d).frame = m.frame) ∨ (trace m i d).frame = m.frame + 1 := by
    intro d
    induction d with
    | zero => exact fun _ => Or.inl ⟨A, ⟨hs, Fu', hw⟩, rfl⟩
    | succ d ih =>
      intro hx
      rcases ih (fun j hj => hx j (by omega)) with ⟨A, h1, h2⟩ | h1
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true) := by simp [h2, hh]
        have e : trace m i (d + 1) = (go step (trace m i d)).2 := by
          show nxt (m.frame + 1) (trace m i d) = _
          simp only [nxt, if_neg hn]
        rw [e]
        rcases (SideAcross.live_stepP hsp ht hkl hops h1 (hcl d h2) (hH d h2) (hx d (by omega))).2 with ⟨A', a1, _, a3, _⟩ | a1
        · exact Or.inl ⟨A', a1, by rw [a3, h2]⟩
        · exact Or.inr (by rw [a1, h2])
      · have hst : ((trace m i d).frame ≥ m.frame + 1 || (trace m i d).halted) = true := by simp [h1]
        have e : trace m i (d + 1) = trace m i d := by
          show nxt (m.frame + 1) (trace m i d) = _
          simp only [nxt, if_pos hst]
        rw [e]
        exact Or.inr h1
  intro k hx hf
  rcases key k (fun j hj => hx j (by omega)) with ⟨A, h1, h2⟩ | h1
  · exact ⟨A, h1.1, (SideAcross.live_stepP hsp ht hkl hops h1 (hcl k h2) (hH k h2) (hx k (Nat.le_refl _))).1⟩
  · omega

end

/-! ## On the ROM: one frame, and the frames up to the touch's frame -/

section Frames
variable {m0 : Machine}

/-- **One frame that starts with `PoleOffset.InvS`**: up to its first store of the routine, the mode or the task by its address, each instruction of the
frame but the parser's store of a column writes the control byte through an index or a pointer only in the castle's loop of rows (`ResidC`). `hc` is the check on
the ROM; `hcl` is `CleanK` of `FrameKeep.guardE` on the instructions of the frame (the field `keep.cleanE`); `hkb` is `PoleTileKeep.KeepB` on them (the field
`keepB`); `hst` is `StairRow` on them (the field `stairRow`) -/
theorem stair_frame (hc : sCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hS : PoleOffset.InvS sy m0 m)
    (hcl : ∀ j, (trace m i j).frame = m.frame → CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hkb : ∀ j, (trace m i j).frame = m.frame → PoleTileKeep.KeepB sy m0 (trace m i j))
    (hst : ∀ j, (trace m i j).frame = m.frame → StairRow sy m0 (trace m i j)) :
    ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace m i j) = false) → (trace m i k).frame = m.frame → (trace m i k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ¬ ResidC sy (trace m i k) → NoW (PoleBcol.bcOf sy m0).ctlI (trace m i k) := by
  intro k hx hf hpc hr
  cases hk : FrameKeep.CtlStore sy (trace m i k) with
  | true => exact PoleNear.noW_of_storesTo hk _
  | false =>
    simp only [sCheck, Bool.and_eq_true] at hc
    obtain ⟨⟨ht, hw0⟩, hw1⟩ := hc
    obtain ⟨b, hs⟩ := PoleOffset.sim_startO h0 hS
    have hs0 : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (PoleOffset.startO sy m0 b) (trace m i 0) := { hs with pad := TaintRun.mem_top _ }
    have hw : SideAcross.walkP (cfgS sy m0) (FrameKeep.ctlI sy) FrameKeep.fuelK (PoleOffset.startO sy m0 b) = true := by
      cases b with
      | false => exact hw0
      | true => exact hw1
    have hx' : ∀ j, j ≤ k → storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := by
      intro j hj
      rcases Nat.lt_or_ge j k with h | h
      · exact hx j h
      · rw [show j = k by omega]; exact hk
    obtain ⟨B, hsB0, hok⟩ := ok_prefixH (C := cfgS sy m0) (H := StairRow sy m0) cov_spS ht rfl rfl hw hs0
      (fun j hj => PoleOffset.cleanK_O (hcl j hj) (PoleOffset.noW_of_keepB (hkb j hj))) hst k hx' hf
    have hsB : Sim (PipeEntryRule.envOf m0) (m.frame, 2) B (trace m i k) := hsB0
    have hB : B.pc ≠ (PoleBcol.bcOf sy m0).store := by rw [← hsB.pc]; exact hpc
    have hok' : okS sy (PoleNear.nearOf sy m0) (PipeEntryRule.envOf m0) B = true := hok
    simp only [okS, Bool.or_eq_true, beq_iff_eq] at hok'
    rcases hok' with (h | h) | h
    · exact absurd h hB
    · exact PoleNear.noW_of_missT hsB h
    · exact absurd (show residC sy (trace m i k).pc = true by rw [hsB.pc]; exact h) hr

/-- **On every frame up to the touch's frame that starts with `PoleOffset.InvS`**, up to its first store of the routine, the mode or the task by its
address, each instruction of the frame but the parser's store of a column writes the control byte through an index or a pointer only in the castle's loop
(`ResidC`). `hcK` is the check of the walk of `FrameKeep` (every frame starts in control), `hc` the check of this file, `hkb` the field `keepB`, `hst` the field
`stairRow` -/
theorem stair_frames {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true) (hc : sCheck sy m0 = true)
    (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hkb : ∀ n, n < Fr.ix g → ∀ k, PoleTileKeep.KeepB sy m0 (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → PoleOffset.InvS sy m0 (Fr.all n) → (∀ k, StairRow sy m0 (trace (Fr.all n) (Fr.inp n) k)) →
      ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ (PoleBcol.bcOf sy m0).store →
      ¬ ResidC sy (trace (Fr.all n) (Fr.inp n) k) → NoW (PoleBcol.bcOf sy m0).ctlI (trace (Fr.all n) (Fr.inp n) k) := by
  intro n hn hS hst
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  exact stair_frame hc a1 hS (fun j _ => Fr.cleanE n hn j) (fun j _ => hkb n hn j) (fun j _ => hst j)

end Frames

end Smbrta.PoleStair
