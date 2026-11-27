import Theorems.SurfaceFrames
import Theorems.SubsOnce
import Theorems.PoleUncut

/-!
# Above ground: the castle's loop of rows misses the screen buffers' control byte

The field `PoleJoin.Run.ctlKeep` (round 38) asked, at each instruction of the castle's loop of rows (`PoleStair.ResidC`: from `CRendLoop` to `ChkCFloor`) of
each frame before the touch's frame, that no store through an index or a pointer writes the screen buffers' control byte (`PoleCoin.CtlR`). The loop stores the
rows of a castle's column into the metatile buffer, from the start row `X` up to row 10; a start row of 11 or more would run it over the whole page.

Part e's `AreaInv` (round 39) proves the start row at most 10 at the loop's head (`SideAcross.CastleRow`) on each counted frame before the touch, from the
scroll handler's call on (`SurfaceFrames.OnFrames.frameInv`, `OnFrames.castleRowAt`). Here:

* `ctl_frame`: on a frame with that row, every instruction of the castle's loop writes no control byte through an index or a pointer. Three walks:
  * the walk of `SideAcross.near_sideA` (its table, its split of `X` at the loop's head by `CastleRow`) with the test `okX`: in the castle's loop the store's
    target misses the control byte (`PoleNear.missT`), from the scroll handler's call to the frame's end (`castle_frameX`);
  * a walk of the frame from its start to the player's routine (`walkT`, the walk of `SubsOnce` with a test of each `pc`, on a table of its own): no instruction
    before the first arrival at the player's routine is in the castle's loop or at the scroll handler's call; a frame that never comes to the routine has no
    instruction in the loop;
  * the same walk on `SubsOnce`'s table, from the frame's start to the scroll handler's call: no instruction before it is in the castle's loop.
* `castle_all`: every frame before the touch's frame, counted or not, has the row where `ctl_frame` asks it (`RowAt`): a counted frame by part e's walk
  (`OnFrames.frameInv`), a frame that is not counted by `OnFrames.lagNo` (it does not come to the player's routine).
* So the field `ctlKeep` is gone (`PoleJoin.Run.ctlR`).

The searches that make the tables are no part of the proof; the check is `xCheck`. There is no game data in this file. Page: `1-1/f-6-17-24-PoleCastle.md`.
-/

namespace Smbrta.PoleCastle

open TaintRun
open PipeEntryRule (trace)
open PipeTransition (frame)
open PipeTransitionAll (go)
open FrameKeep (CfgK CleanK preK kstep coverK endOK)

/-! ## The walk of `SubsOnce` with a test of each `pc` -/

/-- **The walk**: `SubsOnce.walkS1` (from `A`, step by step, until every path comes to `Q`, ends the frame at the start of a frame, or reaches a state of the
table), and the `pc` of every state before `Q` meets `tp` -/
def walkT (C : CfgK) (Q : UInt16) (tp : UInt16 → Bool) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => tp A.pc && (preK C.S C.G A).all fun A₁ => (kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B =>
      if B.k == A.k then (if B.pc == Q then true else (C.cut.get! B.pc.toNat != 0 && coverK C B) || walkT C Q tp n B)
      else B.k == A.k + 1 && endOK C.G B

section
variable {C : CfgK} {Q : UInt16} {tp : UInt16 → Bool} {Fu : Nat} {F : Nat × UInt8}

/-- `A` covers `m`, and a walk from `A` succeeds -/
def LiveT (C : CfgK) (Q : UInt16) (tp : UInt16 → Bool) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop := Sim C.E F A m ∧ ∃ n, walkT C Q tp n A = true

theorem tp_of_live {A : AS} {m : Machine} (hl : LiveT C Q tp F A m) : tp m.pc = true := by
  obtain ⟨hs, n, hw⟩ := hl
  cases n with
  | zero => simp [walkT] at hw
  | succ n =>
    simp only [walkT, Bool.and_eq_true] at hw
    rw [hs.pc]
    exact hw.1

theorem live_stepT (ht : C.t.all (walkT C Q tp Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    {A : AS} {m : Machine} (hl : LiveT C Q tp F A m) (hh : CleanK C.G C.S.store m) :
    (∃ A', LiveT C Q tp F A' (go step m).2 ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot ∧ (go step m).2.pc ≠ Q) ∨
    ((go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot ∧ (go step m).2.pc = Q ∧ ∃ B, Sim C.E F B (go step m).2) ∨
    ((go step m).2.frame = m.frame + 1 ∧ ∃ B, endOK C.G B = true ∧ Sim C.E F B (go step m).2) := by
  obtain ⟨hs, n, hw⟩ := hl
  cases n with
  | zero => simp [walkT] at hw
  | succ n =>
    obtain ⟨A₁, hA, hs1, hk1⟩ := FrameKeep.cov_preK hh hs
    obtain ⟨r, hr, hB⟩ := FrameKeep.s_kstep hops hT hh hs1
    simp only [walkT, Bool.and_eq_true, List.all_eq_true] at hw
    have hw2 := hw.2 A₁ hA r hr
    cases r with
    | none => simp at hw2
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      dsimp only at hw2
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · rw [hk1] at k1
        rw [if_pos (by simp [k1])] at hw2
        by_cases hq : B.pc = Q
        · exact Or.inr (Or.inl ⟨k2, k3, by rw [h1.pc]; exact hq, B, h1⟩)
        · rw [if_neg (by simp [hq])] at hw2
          have hq' : (go step m).2.pc ≠ Q := by rw [h1.pc]; exact hq
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hw2
          rcases hw2 with ⟨_, h3⟩ | h3
          · obtain ⟨D, hD, hsD, _⟩ := SubsOnce.cover_of (P := fun D => walkT C Q tp Fu D = true) (Array.all_eq_true_iff_forall_mem.1 ht) hkl h1 h3
            exact Or.inl ⟨D, ⟨hsD, Fu, hD⟩, k2, k3, hq'⟩
          · exact Or.inl ⟨B, ⟨h1, n, h3⟩, k2, k3, hq'⟩
      · rw [hk1] at k1
        rw [if_neg (by simp [k1])] at hw2
        simp only [Bool.and_eq_true, beq_iff_eq] at hw2
        exact Or.inr (Or.inr ⟨k2, B, hw2.2, h1⟩)

/-- **The walk: from `k` to the first arrival at `Q`, with the test on the way.** The machine `k` instructions into the frame of `m`, covered by a state from
which the walk succeeds, comes to `Q` at a first instruction `k₁ > k`, and each instruction from `k` to before `k₁` meets `tp`; or it never comes to `Q` after
`k`, and each instruction of the frame from `k` on meets `tp`. -/
theorem run_T (ht : C.t.all (walkT C Q tp Fu) = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    (hQ : Q ≠ C.G.idle) {m : Machine} {i : UInt8} {k Fu' : Nat} {A : AS} (hw : walkT C Q tp Fu' A = true) (hs : Sim C.E F A (trace m i k))
    (hf : (trace m i k).frame = m.frame) (hd : m.fdot + 3 * k ≤ (trace m i k).fdot) (hcl : ∀ j, CleanK C.G C.S.store (trace m i j)) :
    (∃ k₁, k < k₁ ∧ (trace m i k₁).pc = Q ∧ (∀ j, k < j → j < k₁ → (trace m i j).pc ≠ Q) ∧ (trace m i k₁).frame = m.frame ∧
      m.fdot + 3 * k₁ ≤ (trace m i k₁).fdot ∧ (∃ B, Sim C.E F B (trace m i k₁)) ∧ ∀ j, k ≤ j → j < k₁ → tp (trace m i j).pc = true) ∨
    ((∀ j, k < j → (trace m i j).pc ≠ Q) ∧ ∀ j, k ≤ j → (trace m i j).frame = m.frame → tp (trace m i j).pc = true) := by
  have key : ∀ d, (∃ A, LiveT C Q tp F A (trace m i (k + d)) ∧ (trace m i (k + d)).frame = m.frame ∧ m.fdot + 3 * (k + d) ≤ (trace m i (k + d)).fdot ∧
        (∀ j, k < j → j ≤ k + d → (trace m i j).pc ≠ Q) ∧ ∀ j, k ≤ j → j < k + d → tp (trace m i j).pc = true) ∨
      (∃ k₁, k < k₁ ∧ k₁ ≤ k + d ∧ (trace m i k₁).pc = Q ∧ (∀ j, k < j → j < k₁ → (trace m i j).pc ≠ Q) ∧ (trace m i k₁).frame = m.frame ∧
        m.fdot + 3 * k₁ ≤ (trace m i k₁).fdot ∧ (∃ B, Sim C.E F B (trace m i k₁)) ∧ ∀ j, k ≤ j → j < k₁ → tp (trace m i j).pc = true) ∨
      (∃ e, e ≤ k + d ∧ (trace m i e).frame = m.frame + 1 ∧ (trace m i e).pc = C.G.idle ∧ (∀ j, k < j → j ≤ e → (trace m i j).pc ≠ Q) ∧
        ∀ j, k ≤ j → j < e → tp (trace m i j).pc = true) := by
    intro d
    induction d with
    | zero => exact Or.inl ⟨A, ⟨hs, Fu', hw⟩, hf, hd, fun j h1 h2 => absurd h2 (by omega), fun j h1 h2 => absurd h2 (by omega)⟩
    | succ d ih =>
      rcases ih with ⟨A, h1, h2, h3, h4, h6⟩ | h | ⟨e, h1, h2, h3, h4, h6⟩
      · have hh := h1.1.halted
        have htp := tp_of_live h1
        have h6' : ∀ j, k ≤ j → j < k + (d + 1) → tp (trace m i j).pc = true := by
          intro j hj1 hj2
          by_cases h5 : j < k + d
          · exact h6 j hj1 h5
          · rw [show j = k + d by omega]
            exact htp
        have hn : ¬ (((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true) := by simp [h2, hh]
        have e : trace m i (k + (d + 1)) = (go step (trace m i (k + d))).2 := by
          show PipeEntryRule.nxt (m.frame + 1) (trace m i (k + d)) = _
          simp only [PipeEntryRule.nxt, if_neg hn]
        rcases live_stepT ht hkl hops hT h1 (hcl (k + d)) with ⟨A', a1, a3, a4, a5⟩ | ⟨a1, a2, a3, B, b2⟩ | ⟨a1, B, b1, b2⟩
        · rw [← e] at a1 a3 a4 a5
          refine Or.inl ⟨A', a1, a3.trans h2, by omega, fun j hj1 hj2 => ?_, h6'⟩
          by_cases h5 : j ≤ k + d
          · exact h4 j hj1 h5
          · rw [show j = k + (d + 1) by omega]
            exact a5
        · rw [← e] at a1 a2 a3 b2
          exact Or.inr (Or.inl ⟨k + (d + 1), by omega, Nat.le_refl _, a3, fun j hj1 hj2 => h4 j hj1 (by omega), a1.trans h2, by omega, ⟨B, b2⟩, h6'⟩)
        · rw [← e] at a1 b2
          have hpc : (trace m i (k + (d + 1))).pc = C.G.idle := SubsOnce.pc_of_end b1 b2
          refine Or.inr (Or.inr ⟨k + (d + 1), Nat.le_refl _, by rw [a1, h2], hpc, fun j hj1 hj2 => ?_, h6'⟩)
          by_cases h5 : j ≤ k + d
          · exact h4 j hj1 h5
          · rw [show j = k + (d + 1) by omega, hpc]
            exact fun h => hQ h.symm
      · obtain ⟨k₁, h1, h2, h3⟩ := h
        exact Or.inr (Or.inl ⟨k₁, h1, by omega, h3⟩)
      · exact Or.inr (Or.inr ⟨e, by omega, h2, h3, h4, h6⟩)
  have a1 := hs.hi
  have a2 := hs.lim
  have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
  rcases key (fuelPerFrame - k) with ⟨A', h1, _, h3, _, _⟩ | ⟨k₁, h1, _, h3⟩ | ⟨e, _, h2, h3, h4, h6⟩
  · exfalso
    rw [show k + (fuelPerFrame - k) = fuelPerFrame by omega] at h1 h3
    have b1 := h1.1.hi
    have b2 := h1.1.lim
    omega
  · exact Or.inl ⟨k₁, h1, h3⟩
  · right
    refine ⟨fun j hj => ?_, fun j hj hfj => ?_⟩
    · by_cases h5 : j ≤ e
      · exact h4 j hj h5
      · rw [SubsOnce.stays h2 j (by omega), h3]
        exact fun h => hQ h.symm
    · by_cases h5 : j < e
      · exact h6 j hj h5
      · exfalso
        rw [SubsOnce.stays h2 j (by omega), h2] at hfj
        omega

end

/-! ## The two walks before the scroll handler's call -/

section
variable (sy : Syms) (m0 : Machine)

/-- the search from the frame's start to the player's routine: no part of the proof -/
def s0Search : PrevKeep.PS :=
  let G := FrameKeep.guardK sy m0
  PrevKeep.searchFrom sy m0 (PipeEntryRule.envOf m0) [] [] [] [] (fun A => A.pc == sy.PlayerCtrlRoutine) [FrameKeep.startK G [] false, FrameKeep.startK G [] true]

/-- **The table of the walk to the player's routine**: the states of the search, but those at the routine -/
def cfgS0 (P : PrevKeep.PS) : CfgK :=
  SubsOnce.cfgOfX sy m0 (AfterKeep.tableBut (PrevKeep.keyP (FrameKeep.spotOf sy m0) (FrameKeep.guardK sy m0) []) sy.PlayerCtrlRoutine P.X)

/-- the test of the walk to the player's routine: not in the castle's loop of rows, not at the scroll handler's call -/
def tpA (pc : UInt16) : Bool := !PoleStair.residC sy pc && pc != sy.PlayerSubs

/-- the test of the walk to the scroll handler's call: not in the castle's loop of rows -/
def tpS (pc : UInt16) : Bool := !PoleStair.residC sy pc

/-- a walk from the two states of a frame's start and from its table -/
def walksOK (C : CfgK) (Q : UInt16) (tp : UInt16 → Bool) : Bool :=
  let G := FrameKeep.guardK sy m0
  Q != G.idle && decide (G.late < dotsPerFrame) && C.t.all (walkT C Q tp FrameKeep.fuelK) && walkT C Q tp FrameKeep.fuelK (FrameKeep.startK G [] false) &&
    walkT C Q tp FrameKeep.fuelK (FrameKeep.startK G [] true)

/-- **The check of the two walks before the scroll handler's call**: to the player's routine on the table of `s0Search`, and to the scroll handler's call on
the table of `SubsOnce` -/
def preCheck : Bool :=
  walksOK sy m0 (cfgS0 sy m0 (s0Search sy m0)) sy.PlayerCtrlRoutine (tpA sy) &&
    walksOK sy m0 (SubsOnce.cfgS1 sy m0 (SubsOnce.s1Search sy m0)) sy.PlayerSubs (tpS sy)

end

/-! ## The walk of `SideAcross` with the test of the castle's loop -/

section
open SideAcross
variable (sy : Syms) (m0 : Machine)

/-- **What the walk asks at a state**: in the castle's loop of rows the store's target misses the screen buffers' control byte (`PoleNear.missT`) -/
def okX (E : Env) (A : AS) : Bool := !PoleStair.residC sy A.pc || PoleNear.missT (PoleCoin.coinOf sy m0).ctlI E A

/-- **The walk's table**: that of `SideAcross.aCfg` (the split of `X` at the loop's head by `CastleRow`), with the test `okX` -/
def cfgX (starts : List AS) : SideRange.CfgR := { aCfg sy m0 starts with ok := okX sy m0 (PipeEntryRule.envOf m0) }

/-- **The check on the ROM**: `SideAcross.aCheck` with the walk's test `okX` -/
def castleCheck (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := cfgX sy m0 (P.stops.toList.map (setB sy))
  CtrlKeep.ctrlCheck1 (cfgPA sy m0 v q C1 C) && C1.t.all (AfterKeep.walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atA sy C) FrameKeep.fuelK) &&
    tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK

/-- **The check of this file**: the walk of the castle's loop, the two walks before the scroll handler's call, and the two routines' places apart -/
def xCheck (v : UInt8) : Bool := castleCheck sy m0 v && preCheck sy m0 && sy.PlayerSubs != sy.PlayerCtrlRoutine

/-- the search of `SideAcross.searchA` with the test `okX`, for a program (no part of the proof): its failures, the places of the failures, the table's size -/
def xFails (v : UInt8) : Nat × List Nat × Nat :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let S := FrameKeep.spotOf sy m0
  let G := guardA sy m0
  let E := PipeEntryRule.envOf m0
  let key := SideLoop.keyL sy S G
  let X := (P.stops.toList.map (setB sy)).foldl (SideRange.routeB S G SideRange.zKeep key) {}
  let R := (searchI S G E key (aRows E).toArray (spC sy E) (okX sy m0 E) (FrameKeep.ctlI sy) SideRange.zKeep SideRange.zKeep (invL sy) SideRange.wLim
    1000000000 { P := { X } }).1.P
  (R.X.fails, R.X.failPcs.toList.map (·.1), R.X.done.size)

end

/-! ## One frame -/

section Frame

variable {sy : Syms} {m0 : Machine}

/-- **The castle's start row where `ctl_frame` asks it**: if the frame comes to the player's routine, then from its first arrival at the scroll handler's call
after `CtrlKeep.arrAt` on, at each instruction of the frame, `SideAcross.CastleRow` (as part e's `OnFrames.castleRowAt` gives it) -/
def RowAt (sy : Syms) (m : Machine) (i : UInt8) : Prop :=
  (∃ n₀, (trace m i n₀).pc = sy.PlayerCtrlRoutine ∧ (trace m i n₀).frame = m.frame) →
    ∀ k n, CtrlKeep.arrAt sy m i ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → SideAcross.CastleRow sy (trace m i n)

/-- **The walk of `SideAcross.near_sideA` with the test `okX`** (its proof, with `cfgX` for `aCfg`): on a frame in control with `SideAcross.FactsAt` and the
castle's start row from the scroll handler's call on, from that call `kq` to the frame's end, each instruction of the castle's loop of rows writes no control
byte through an index or a pointer -/
theorem castle_frameX {v : UInt8} (hr : castleCheck sy m0 v = true) (hk : SideAcross.keepCheckA sy m0 v = true) {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hrow : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → SideAcross.CastleRow sy (trace m i n)) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      ∀ j, kq ≤ j → (trace m i j).frame = m.frame → PoleStair.ResidC sy (trace m i j) → PoleBcol.NoW (PoleCoin.coinOf sy m0).ctlI (trace m i j) := by
  simp only [castleCheck, Bool.and_eq_true] at hr
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hr
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp3
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp3
  generalize AfterKeep.q1Search sy m0 v cuts = P at hp1 hp2 hp3
  rcases CtrlKeep.cut_or_end2 (C := SideAcross.cfgPA sy m0 v q (AfterKeep.q1Cfg sy m0 v P) (cfgX sy m0 (P.stops.toList.map (SideAcross.setB sy))))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : AfterKeep.walkQ1 (AfterKeep.q1Cfg sy m0 v P) (FrameKeep.ctlI sy) sy.PlayerSubs
        (SideAcross.atA sy (cfgX sy m0 (P.stops.toList.map (SideAcross.setB sy)))) FrameKeep.fuelK
        (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, fun j hj hfj hres => ?_⟩
    have e1 := SideAcross.keep_cutA hk h0 hclK a1 a2 a4
    have e2 := SideAcross.keep_subsA hc hk h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have hI : SideAcross.InvB sy (trace m i kq) := by
      unfold SideAcross.InvB
      rw [e2 (SideAcross.bcpI sy) (by simp), e2 (SideAcross.sdoI sy) (by simp), e1 (SideAcross.bcpI sy) (by simp), e1 (SideAcross.sdoI sy) (by simp)]
      exact hF.1
    have hw1 : SideAcross.walkP (cfgX sy m0 (P.stops.toList.map (SideAcross.setB sy))) (FrameKeep.ctlI sy) FrameKeep.fuelK (SideAcross.setB sy Bq) = true := hatq
    obtain ⟨B', hsB, hok⟩ := SideAcross.okP_all (C := cfgX sy m0 (P.stops.toList.map (SideAcross.setB sy))) SideAcross.cov_spC hp3 rfl rfl hw1
      (SideAcross.sim_setB hsq hI) hfq hdq
      (fun j _ hfj => SideAcross.cleanK_A (hcl j) (hF.2 j hfj)) (fun j' hj' hfj' => hrow kq j' (Nat.le_of_lt hkq) hj' hqq hfj') hx' j hj hfj
    have hok' : okX sy m0 (PipeEntryRule.envOf m0) B' = true := hok
    simp only [okX, Bool.or_eq_true, Bool.not_eq_true'] at hok'
    rcases hok' with h | h
    · exfalso
      have e : PoleStair.residC sy (trace m i j).pc = true := hres
      rw [hsB.pc] at e
      rw [e] at h
      cases h
    · exact PoleNear.noW_of_missT hsB h
  · exact absurd harr (hno n₀ hf0)

theorem walksOK_parts {C : CfgK} {Q : UInt16} {tp : UInt16 → Bool} (h : walksOK sy m0 C Q tp = true) :
    Q ≠ (FrameKeep.guardK sy m0).idle ∧ (FrameKeep.guardK sy m0).late < dotsPerFrame ∧ C.t.all (walkT C Q tp FrameKeep.fuelK) = true ∧
      walkT C Q tp FrameKeep.fuelK (FrameKeep.startK (FrameKeep.guardK sy m0) [] false) = true ∧
      walkT C Q tp FrameKeep.fuelK (FrameKeep.startK (FrameKeep.guardK sy m0) [] true) = true := by
  simp only [walksOK, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **A walk before `Q` from the frame's start** (`run_T` from the two states of a frame's start, `walksOK`): the frame comes to `Q` a first time at `k₁`, and
each instruction before meets `tp`; or it never comes to `Q`, and each instruction of the frame meets `tp`. `C` is a table of `SubsOnce.cfgOfX`. -/
theorem walks_run {C : CfgK} {Q : UInt16} {tp : UInt16 → Bool} (hC : C.E = PipeEntryRule.envOf m0 ∧ C.ops = (aRows (PipeEntryRule.envOf m0)).toArray ∧
      C.S = FrameKeep.spotOf sy m0 ∧ C.G = FrameKeep.guardK sy m0 ∧ C.kl = C.t.map PipeWrites.knownOf)
    (h : walksOK sy m0 C Q tp = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) :
    (∃ k₁, 0 < k₁ ∧ (trace m i k₁).pc = Q ∧ (∀ j, j < k₁ → (trace m i j).pc ≠ Q) ∧ (trace m i k₁).frame = m.frame ∧
      m.fdot + 3 * k₁ ≤ (trace m i k₁).fdot ∧ (∃ B, Sim (PipeEntryRule.envOf m0) (m.frame, 2) B (trace m i k₁)) ∧ ∀ j, j < k₁ → tp (trace m i j).pc = true) ∨
    ((∀ j, (trace m i j).pc ≠ Q) ∧ ∀ j, (trace m i j).frame = m.frame → tp (trace m i j).pc = true) := by
  obtain ⟨hE, hops, hS, hGd, hkl⟩ := hC
  obtain ⟨hQ, _, ht, hs0, hs1⟩ := walksOK_parts h
  obtain ⟨b, hs⟩ := FrameKeep.sim_startK (E := PipeEntryRule.envOf m0) (W := []) rfl h0 (fun w hw => absurd hw (List.not_mem_nil))
  have hs' : Sim C.E (m.frame, 2) (FrameKeep.startK (FrameKeep.guardK sy m0) [] b) (trace m i 0) := by
    rw [hE]
    exact { hs with pad := mem_top _ }
  have hw0 : walkT C Q tp FrameKeep.fuelK (FrameKeep.startK (FrameKeep.guardK sy m0) [] b) = true := by
    cases b with
    | false => exact hs0
    | true => exact hs1
  have hp0 : (trace m i 0).pc ≠ Q := by
    show m.pc ≠ Q
    rw [h0.pc]
    exact fun e => hQ e.symm
  have hT : 2 ≤ (m.frame, (2 : UInt8)).2.toNat := by show 2 ≤ (2 : UInt8).toNat; decide
  have hQ' : Q ≠ C.G.idle := by rw [hGd]; exact hQ
  have hcl' : ∀ j, CleanK C.G C.S.store (trace m i j) := by rw [hGd, hS]; exact hcl
  have hops' : C.ops = (aRows C.E).toArray := by rw [hops, hE]
  rcases run_T (F := (m.frame, 2)) ht hkl hops' hT hQ' (k := 0) hw0 hs' rfl (by show m.fdot + 3 * 0 ≤ m.fdot; omega) hcl' with
    ⟨k₁, h1, h2, h3, h4, h5, ⟨B, hB⟩, h6⟩ | ⟨hno, htp⟩
  · refine Or.inl ⟨k₁, h1, h2, fun j hj => ?_, h4, h5, ⟨B, by rw [← hE]; exact hB⟩, fun j hj => h6 j (Nat.zero_le _) hj⟩
    by_cases hj0 : j = 0
    · subst hj0
      exact hp0
    · exact h3 j (by omega) hj
  · refine Or.inr ⟨fun j => ?_, fun j hj => htp j (Nat.zero_le _) hj⟩
    by_cases hj0 : j = 0
    · subst hj0
      exact hp0
    · exact hno j (by omega)

/-- **One frame in control with the castle's start row** (`RowAt`): each instruction of the castle's loop of rows writes no control byte through an index or a
pointer. The frame starts in control, its instructions meet `CleanK` of `FrameKeep.guardE` and write neither the routine, nor the mode, nor the task by its
address, it starts with `AreaOK v` and `SideAcross.FactsAt`. `hX` is the check on the ROM, `hac` that of part e's `SideAcross` (its walks of the two bytes of
`FactsAt` up to the scroll handler's call). Three walks: before the first arrival at the player's routine no instruction is in the loop or at the scroll
handler's call, and a frame that never arrives has no instruction in the loop (`preCheck`, the walk to the routine); before the first arrival at the scroll
handler's call no instruction is in the loop (`preCheck`, the walk of `SubsOnce`'s table); from there on the walk of `castle_frameX`. -/
theorem ctl_frame {v : UInt8} (hX : xCheck sy m0 v = true) (hac : SideAcross.check sy m0 v = true) (hck : CtrlKeep.ctrlCheck sy m0 = true) {m : Machine}
    {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) (hrow : RowAt sy m i) :
    ∀ k, (trace m i k).frame = m.frame → PoleStair.ResidC sy (trace m i k) → PoleBcol.NoW (PoleCoin.coinOf sy m0).ctlI (trace m i k) := by
  intro k hfk hres
  simp only [xCheck, preCheck, Bool.and_eq_true, bne_iff_ne, ne_eq] at hX
  obtain ⟨⟨hcX, hA, hS⟩, hne⟩ := hX
  have hclK : ∀ n, CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) :=
    fun n => FrameKeep.cleanK_of_F (FrameKeep.cleanK_of_E (hcl n))
  have hres' : PoleStair.residC sy (trace m i k).pc = true := hres
  -- the walk to the player's routine
  rcases walks_run ⟨rfl, rfl, rfl, rfl, rfl⟩ hA h0 hclK with ⟨n₀, _, a2, a3, a4, a5, ⟨B0, hB0⟩, a6⟩ | ⟨_, htp⟩
  · -- the walk to the scroll handler's call
    rcases walks_run ⟨rfl, rfl, rfl, rfl, rfl⟩ hS h0 hclK with ⟨k₁, _, b2, b3, _, _, _, b6⟩ | ⟨_, htp⟩
    · have hn0 : n₀ < fuelPerFrame := by
        have c1 := hB0.hi
        have c2 := hB0.lim
        have c3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
        omega
      have harr : CtrlKeep.arrAt sy m i = n₀ := CtrlKeep.arrAt_eq a2 a3 (Nat.le_of_lt hn0)
      have hrow' : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → SideAcross.CastleRow sy (trace m i n) := by
        rw [← harr]
        exact hrow ⟨n₀, a2, a4⟩
      obtain ⟨kq, hkq, hqq, _, hbq, H⟩ := castle_frameX hcX (SideAcross.check_parts hac).2 h0 hcl hx hck hv hF a2 a4 a3 hrow'
      -- the first arrival at the scroll handler's call is after `n₀`
      have hk1 : n₀ < k₁ := by
        rcases Nat.lt_or_ge n₀ k₁ with h | h
        · exact h
        · exfalso
          rcases Nat.lt_or_eq_of_le h with h' | h'
          · have := a6 k₁ h'
            simp only [tpA, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
            exact this.2 b2
          · rw [h'] at b2
            rw [a2] at b2
            exact hne b2.symm
      have hkk : k₁ = kq := by
        rcases Nat.lt_trichotomy k₁ kq with h | h | h
        · exact absurd b2 (hbq k₁ hk1 h)
        · exact h
        · exact absurd hqq (b3 kq h)
      -- the instruction `k` is not before `k₁`
      have hk : k₁ ≤ k := by
        rcases Nat.lt_or_ge k k₁ with h | h
        · exfalso
          have := b6 k h
          simp only [tpS, Bool.not_eq_true'] at this
          rw [hres'] at this
          cases this
        · exact h
      rw [hkk] at hk
      exact H k hk hfk hres
    · exfalso
      have := htp k hfk
      simp only [tpS, Bool.not_eq_true'] at this
      rw [hres'] at this
      cases this
  · exfalso
    have := htp k hfk
    simp only [tpA, Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [hres'] at this
    cases this.1


/-! ## Every frame before the touch's frame -/

section Run
variable {B : PoleJoin.Box} {T J g : Nat} {seq : Nat → Machine} {S : FrameKeep.RealRun} {a : Nat} {K : FrameKeep.Frames sy m0 S a g seq}

/-- each frame before the counted frame `g'` lies between two counted frames: after the end of `j − 1`, up to the end of `j` -/
theorem locate (K : FrameKeep.Frames sy m0 S a g seq) : ∀ g', ∀ n, n < K.ix g' → ∃ j, 1 ≤ j ∧ j ≤ g' ∧ K.ix (j - 1) ≤ n ∧ n < K.ix j := by
  intro g'
  induction g' with
  | zero =>
    intro n hn
    rw [K.ix0] at hn
    omega
  | succ g' ih =>
    intro n hn
    by_cases h : n < K.ix g'
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih n h
      exact ⟨j, h1, by omega, h3, h4⟩
    · exact ⟨g' + 1, by omega, Nat.le_refl _, by simpa using Nat.le_of_not_lt h, hn⟩

/-- **The castle's start row on every frame before the touch's frame** (`RowAt`), counted or not, from part e's walk: a frame that is not counted does not come
to the player's routine (`SurfaceFrames.OnFrames.lagNo`); a counted frame `j` starts with `AreaInv.Inv` (`OnFrames.invAll`, `OnFrames.invLag`), so the walk of
`AreaInv.frame_inv` gives the row from its scroll handler's call on (`OnFrames.frameInv`), and the frame comes to that call once after the arrival
(`GuardE.subs_onceE`). The proof is that of part e's `OnFrames.castleRowAt`, which has one more premise that it does not use. -/
theorem castle_all (hck : CtrlKeep.ctrlCheck sy m0 = true) (O : SurfaceFrames.OnFrames sy m0 B T J g seq K)
    (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n)) {v : UInt8} (Ar : SurfaceFrames.AreaRun sy m0 K v) :
    ∀ n, n + 1 < K.ix g → RowAt sy (K.all n) (K.inp n) := by
  intro n hn
  obtain ⟨j, h1, h3, hlo, hhi⟩ := locate K g n (by omega)
  by_cases hl : n + 1 < K.ix j
  · intro ⟨n₀, hp, hf⟩
    exact absurd hp (O.lagNo hck Ar hst j h1 h3 n hlo hl n₀ hf)
  · have he : n = K.ix j - 1 := by omega
    have hjg : j < g := by
      rcases Nat.lt_or_ge j g with h | h
      · exact h
      · have : j = g := by omega
        subst this
        omega
    have hfm : K.all n = K.fm j := by rw [he]; rfl
    have hpd : K.inp n = K.pad j := by rw [he]; rfl
    intro _
    rw [hfm, hpd]
    intro k n' hk hkn hpc hfn
    have a2 := K.ix_mono j g (by omega) (Nat.le_refl g)
    have a3 := K.order j hjg
    have a5 := K.ix_mono 0 j (by omega) (by omega)
    have harr := O.arrive hck hst h1 (by omega)
    have hAf : CtrlKeep.AreaOK sy v (O.fm j) := Ar.all _ (by omega)
    have h0 := SurfaceFrames.start_fm hst h1 (by omega)
    have hclE := K.cleanE (K.ix j - 1) (by show K.ix j - 1 < K.ix g; omega)
    have hxs := K.noStore (K.ix j - 1) (by show K.ix j - 1 + 1 < K.ix g; omega)
    have honce := GuardE.subs_onceE hck Ar.keep h0 hclE hxs hAf harr.1 harr.2.1 harr.2.2
    have hI : AreaInv.Inv (AreaCastle.placesOf sy m0) (K.fm j) :=
      AreaInv.inv_of_eq (O.invAll hck hst Ar (j - 1) (by omega)) (O.invLag hck hst Ar h1 (by omega))
    obtain ⟨kq, hkq, hqq, _, H, _⟩ := O.frameInv hck hst Ar h1 hjg hI
    have hkk : k = kq := honce k kq hk (Nat.le_of_lt hkq) hpc hqq
    subst hkk
    exact H n' hkn hfn

end Run

end Frame

end Smbrta.PoleCastle
