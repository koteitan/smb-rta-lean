import Theorems.SideBound
import Theorems.ScrollRule

/-!
# Above ground: pieces for the clamp's case of `Moves.stop`

Round 45 (`PlatformOff`, page `1-1/e-2-10-3-35-PlatformOff.md`) asked the field `SurfaceFrames.Moves.stop` only after frames that all follow `hstep`, and found
that a proof needs four pieces. Here are the pieces that are facts of single frames, proved:

* **The side collision's timer falls by exactly one** from the frame's start to the scroll handler's call (`side_fall`): on a frame that starts in control
  with the master timer control 0 and the timer `s` at most the push's value `t`, the timer at the first arrival at the player's routine is `decT s` (0 for
  `s = 0`, else `s − 1`), and the scroll handler's call has that value too. `SideBound.side_cutS` proves the first part for one value of `s`, when walk 1 of
  `SideBound` checks that value; round 42 checked it only for 0 and `t`, and `SideTimer.side_at` gives "by one at most" for the others. Here the check runs
  for every value from 0 to `t` (`checkAll`).

* **The scroll's amount, exactly** (`scroll_exact`, `scroll_callX`): from the scroll handler's entry to the clamp's call (and for the whole call from
  `PlayerSubs` to the instruction after it), the left edge is kept when the scroll is not allowed (`ScrollRule.Allows`: the lock 0, his place byte at least
  `thr1`, the side timer 0, `1 ≤ X ≤ 128`), and moves by `yOf` when it is: `X` when his place byte is at least `thr2` or `X` is below the code's `two`, else
  `X − 1`. `ScrollRule.scroll_call` kept only `Y ≤ X`. The proof is that of `ScrollRule.scroll_of_facts` with `Y` followed; the check is `ScrollRule.check`.
* The position at the scroll handler's call, `P(Q) = P(a) + 16·v(Q)`, needs no field: `SurfaceFrames.Moves.moveQ` (round 42), and `SurfaceFrames.Moves.moveQM`
  (round 46) on a frame whose pressed side is masked.

`SurfaceFrames` uses the pieces for the bound of the potential (`SurfaceFrames.OnFrames.frameAtQ`, `phiStep`, `phiAll`), which makes the field `Moves.stop`
a theorem (`SurfaceFrames.OnFrames.stopAt`). The search of each walk is no part of the proof: the check walks every state of its table. No game data. Page:
`1-1/e-2-10-3-36-StopParts.md`.
-/

namespace Smbrta.StopParts

open PipeEntryRule (trace)

variable {sy : Syms} {m0 : Machine}

/-! ## The side collision's timer up to the scroll handler's call -/

/-- **The check of walk 1 of `SideBound` for every value of the timer from 0 to the push's value** -/
def checkAll (sy : Syms) (m0 : Machine) : Bool :=
  (List.range ((PushTimer.pushT sy m0).toNat + 1)).all fun t =>
    SideBound.ctrlCheckS (SideBound.cfgS sy m0 t.toUInt8) (SideBound.ksOf sy m0 t.toUInt8)

/-- **At the first arrival at the player's routine the timer has fallen by exactly one** (or stays 0), on a frame that starts with the master timer control 0
and the timer at most the push's value -/
theorem side_fall_cut (hc : checkAll sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (htc : m.ram.get! (TimerZero.tcI sy) = 0) (hs : (m.ram.get! (SideBound.sI sy m0)).toNat ≤ (PushTimer.pushT sy m0).toNat)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) {k : Nat}
    (hk : (trace m i k).pc = sy.PlayerCtrlRoutine) (hf : (trace m i k).frame = m.frame)
    (hfirst : ∀ j, j < k → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) :
    (trace m i k).ram.get! (SideBound.sI sy m0) = SideBound.decT (m.ram.get! (SideBound.sI sy m0)) := by
  have h1 := List.all_eq_true.1 hc (m.ram.get! (SideBound.sI sy m0)).toNat (List.mem_range.2 (by omega))
  have e : ((m.ram.get! (SideBound.sI sy m0)).toNat).toUInt8 = m.ram.get! (SideBound.sI sy m0) := UInt8.ofNat_toNat
  rw [e] at h1
  exact SideBound.side_cutS h1 h0 htc rfl hcl hk hf hfirst

/-- **At the scroll handler's call the timer has fallen by exactly one** (or stays 0): `side_fall_cut`, and the walk of `PlaceKeep` keeps it from the player's
routine to the call (as in `SideBound.side_subs`) -/
theorem side_fall (hc : CtrlKeep.ctrlCheck sy m0 = true) (hca : checkAll sy m0 = true) {v : UInt8} (hpl : PlaceKeep.placeCheck sy m0 v = true)
    {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m)
    (htc : m.ram.get! (TimerZero.tcI sy) = 0) (hs : (m.ram.get! (SideBound.sI sy m0)).toNat ≤ (PushTimer.pushT sy m0).toNat) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    (trace m i k).ram.get! (SideBound.sI sy m0) = SideBound.decT (m.ram.get! (SideBound.sI sy m0)) := by
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  rw [PlaceKeep.keep_place hc hpl h0 hcl hx hv harr hf0 hfirst hk hpc hb (SideBound.sI sy m0) List.mem_cons_self]
  exact side_fall_cut hca h0 htc hs hclK harr hf0 hfirst

/-! ## The scroll's amount, exactly -/

section Scroll
open ScrollRule FrameModel ImpedePosition

variable {E : Rom} {P : Places}

/-- **The scroll's amount `Y`** that the scroll handler adds to the left edge when the scroll is allowed: the amount `X` when his place on the screen is at
least the second threshold (`thr2`) or `X` is below the code's `two`, else `X − 1` -/
def yOf (P : Places) (m : Machine) : UInt8 :=
  if P.thr2 ≤ m.ram.get! P.pfs then amountOf P m else if amountOf P m < P.two then amountOf P m else amountOf P m - 1

/-- **The end of the scroll's part, exactly**: as `ScrollRule.Ends`, and the left edge is kept when the scroll is not allowed, and moves by `yOf` when it is -/
def EndsX (E : Rom) (P : Places) (R R' : Machine) : Prop :=
  Good E R' ∧ R'.pc = P.chk ∧ R'.s = R.s ∧ (∀ i ∈ posW P, R'.ram.get! i = R.ram.get! i) ∧ (∀ i ∈ stk2 R.s, R'.ram.get! i = R.ram.get! i) ∧
    ((¬ Allows P R ∧ left16 P R' = left16 P R) ∨ (Allows P R ∧ left16 P R' = (left16 P R + (yOf P R).toNat) % 65536))

theorem not_le_of_lt' {x t : UInt8} (h : x < t) : ¬ t ≤ x := fun h2 => absurd (Nat.lt_of_lt_of_le (UInt8.lt_iff_toNat_lt.1 h) (UInt8.le_iff_toNat_le.1 h2)) (Nat.lt_irrefl _)

theorem finishX (F : Facts E P) {R R' : Machine} {W : List Nat} (h : Seg E W R R') (hW : ∀ i ∈ posW P, i ∈ W) (hS : ∀ i ∈ stk2 R.s, i ∈ W) (hg : Good E R')
    (hpc : R'.pc = P.chk) (hl : (¬ Allows P R ∧ left16 P R' = left16 P R) ∨ (Allows P R ∧ left16 P R' = (left16 P R + (yOf P R).toNat) % 65536)) :
    ∃ k, EndsX E P R (stepN k R) ∧ InFrameN E R k := by
  obtain ⟨k, e, f, s, w⟩ := h
  subst e
  exact ⟨k, ⟨hg, hpc, s, fun i hi => w i (hW i hi) (lt_pos F hi), fun i hi => w i (hS i hi) (stk_lt hi), hl⟩, f⟩

/-- the way out without a scroll, when the scroll is not allowed -/
theorem exit_initX (F : Facts E P) {R Ri : Machine} (h : Seg E (kw P R.s) R Ri) (hg : Good E Ri) (hpc : Ri.pc = P.init) (hna : ¬ Allows P R) :
    ∃ k, EndsX E P R (stepN k R) ∧ InFrameN E R k := by
  have A : At E {cAt P.init with s := Ri.s} Ri := mkAt hg hpc (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨k, _, A1, W1, C1⟩ := piece0_spec F.init A
  have S : Seg E (kw P R.s) R (stepN k Ri) :=
    h.trans (seg_of A1.s W1 C1) (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
  exact finishX F S (fun i hi => List.mem_append_left _ (List.mem_append_right _ hi)) (fun i hi => List.mem_append_right _ hi) A1.good A1.pc
    (Or.inl ⟨hna, left_keep F S (by simp [kw]) (by simp [kw])⟩)

/-- **The scroll's rule, exactly**, on real machines: from the scroll handler's entry to the clamp's call, the stack and the position are kept, and the left
edge is kept when the scroll is not allowed and moves by `yOf` when it is (the proof of `ScrollRule.scroll_of_facts`, with `Y` followed) -/
theorem scroll_exact_of (F : Facts E P) {R : Machine} (hg : Good E R) (hpc : R.pc = P.entry) :
    ∃ k, EndsX E P R (stepN k R) ∧ InFrameN E R k := by
  -- the amount
  have A0 : At E {cA P (R.ram.get! P.xs) (R.ram.get! P.plat) with s := R.s} R := by
    refine mkAt hg hpc ?_ (fun _ h => by cases h) (fun _ h => by cases h)
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · rw [List.mem_singleton.1 hq]
  obtain ⟨k1, _, A1, W1, C1⟩ := piece0_spec (F.amount _ _) A0
  generalize hR1 : stepN k1 R = R1 at A1 W1
  have S1 : Seg E (kw P R.s) R R1 :=
    ⟨k1, hR1, C1, A1.s, fun i hi hl => W1 i (mem_w hi (by simp) (by simp) pos_in stk_in) hl⟩
  have x1 : R1.ram.get! P.xs = amountOf P R := A1.K _ (List.mem_singleton.2 rfl)
  have lk1 : R1.ram.get! P.lockB = R.ram.get! P.lockB := W1 _ (by simp) (lt_lock F)
  have pf1 : R1.ram.get! P.pfs = R.ram.get! P.pfs := W1 _ (by simp) (lt_pfs F)
  have sd1 : R1.ram.get! P.sideB = R.ram.get! P.sideB := W1 _ (by simp) (lt_side F)
  -- the scroll lock
  have B0 : At E {cLock P (R1.ram.get! P.lockB) with s := R1.s} R1 :=
    mkAt A1.good A1.pc (kat rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨k2, _, A2, W2, C2⟩ := piece0_spec (F.lock _) B0
  generalize hR2 : stepN k2 R1 = R2 at A2 W2
  have S2 : Seg E (kw P R.s) R R2 :=
    S1.trans ⟨k2, hR2, C2, A2.s, W2⟩ (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
  by_cases hv : R.ram.get! P.lockB = 0
  case neg =>
    have hpc2 : R2.pc = P.init := by
      have e := A2.pc
      rw [lk1] at e
      simpa [cAt, hv] using e
    exact exit_initX F S2 A2.good hpc2 (fun h => hv h.1)
  have hpc2 : R2.pc = P.pfs1 := by
    have e := A2.pc
    rw [lk1] at e
    simpa [cAt, hv] using e
  have x2 : R2.ram.get! P.xs = amountOf P R := (W2 _ (by simp) (lt_xs F)).trans x1
  have pf2 : R2.ram.get! P.pfs = R.ram.get! P.pfs := (W2 _ (by simp) (lt_pfs F)).trans pf1
  have sd2 : R2.ram.get! P.sideB = R.ram.get! P.sideB := (W2 _ (by simp) (lt_side F)).trans sd1
  -- his place on the screen
  have C0 : At E {cPfs P (R2.ram.get! P.pfs) with s := R2.s} R2 :=
    mkAt A2.good hpc2 (kat rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨k3, _, A3, W3, C3⟩ := piece0_spec (F.pfs _) C0
  generalize hR3 : stepN k3 R2 = R3 at A3 W3
  have S3 : Seg E (kw P R.s) R R3 :=
    S2.trans ⟨k3, hR3, C3, A3.s, W3⟩ (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
  by_cases hw : R.ram.get! P.pfs < P.thr1
  · have hpc3 : R3.pc = P.init := by
      have e := A3.pc
      rw [pf2] at e
      simpa [cAt, hw] using e
    exact exit_initX F S3 A3.good hpc3 (fun h => absurd h.2.1 (not_le_of_lt' hw))
  have hpc3 : R3.pc = P.side := by
    have e := A3.pc
    rw [pf2] at e
    simpa [cAt, hw] using e
  have x3 : R3.ram.get! P.xs = amountOf P R := (W3 _ (by simp) (lt_xs F)).trans x2
  have pf3 : R3.ram.get! P.pfs = R.ram.get! P.pfs := (W3 _ (by simp) (lt_pfs F)).trans pf2
  have sd3 : R3.ram.get! P.sideB = R.ram.get! P.sideB := (W3 _ (by simp) (lt_side F)).trans sd2
  -- the side collision's timer
  have D0 : At E {cSide P (R3.ram.get! P.sideB) with s := R3.s} R3 :=
    mkAt A3.good hpc3 (kat rfl) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨k4, _, A4, W4, C4⟩ := piece0_spec (F.side _) D0
  generalize hR4 : stepN k4 R3 = R4 at A4 W4
  have S4 : Seg E (kw P R.s) R R4 :=
    S3.trans ⟨k4, hR4, C4, A4.s, W4⟩ (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
  by_cases ht : R.ram.get! P.sideB = 0
  case neg =>
    have hpc4 : R4.pc = P.init := by
      have e := A4.pc
      rw [sd3] at e
      simpa [cAt, ht] using e
    exact exit_initX F S4 A4.good hpc4 (fun h => ht h.2.2.1)
  have hpc4 : R4.pc = P.ldy := by
    have e := A4.pc
    rw [sd3] at e
    simpa [cAt, ht] using e
  have x4 : R4.ram.get! P.xs = amountOf P R := (W4 _ (by simp) (lt_xs F)).trans x3
  have pf4 : R4.ram.get! P.pfs = R.ram.get! P.pfs := (W4 _ (by simp) (lt_pfs F)).trans pf3
  -- the amount, decremented
  have E0 : At E {cLdy P (amountOf P R) with s := R4.s} R4 :=
    mkAt A4.good hpc4 (kat x4) (fun _ h => by cases h) (fun _ h => by cases h)
  have hE := F.ldy (amountOf P R)
  unfold ldyCheck at hE
  by_cases hx : xOK (amountOf P R) = true
  case neg =>
    rw [if_neg hx] at hE
    obtain ⟨k5, _, A5, W5, C5⟩ := piece0_spec hE E0
    have S5 : Seg E (kw P R.s) R (stepN k5 R4) :=
      S4.trans (seg_of A5.s W5 C5) (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
    exact exit_initX F S5 A5.good A5.pc (fun h => hx h.2.2.2)
  rw [if_pos hx] at hE
  obtain ⟨k5, _, A5, y5, W5, C5⟩ := piece0Y_spec hE E0
  generalize hR5 : stepN k5 R4 = R5 at A5 y5 W5
  have S5 : Seg E (kw P R.s) R R5 :=
    S4.trans ⟨k5, hR5, C5, A5.s, W5⟩ (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
  have x5 : R5.ram.get! P.xs = amountOf P R := (W5 _ (by simp) (lt_xs F)).trans x4
  have pf5 : R5.ram.get! P.pfs = R.ram.get! P.pfs := (W5 _ (by simp) (lt_pfs F)).trans pf4
  -- the scroll's amount Y at the scroll, and its bounds
  have hYS : ∃ Rs : Machine, Seg E (kw P R.s) R Rs ∧ Good E Rs ∧ Rs.pc = P.scr ∧ Rs.y = yOf P R := by
    have N0 : At E {cNear P (R.ram.get! P.pfs) with s := R5.s} R5 :=
      mkAt A5.good A5.pc (kat pf5) (fun _ h => by cases h) (fun _ h => by cases h)
    obtain ⟨k6, _, A6, y6, W6, C6⟩ := ScreenClamp.pieceY_spec (F.near _ _) N0 y5
    have S6 : Seg E (kw P R.s) R (stepN k6 R5) :=
      S5.trans (seg_of A6.s W6 C6) (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩)
    by_cases hn : R.ram.get! P.pfs < P.thr2
    · have hpc6 : (stepN k6 R5).pc = P.scr := by
        have e := A6.pc
        simpa [cAt, hn] using e
      refine ⟨stepN k6 R5, S6, A6.good, hpc6, ?_⟩
      rw [y6]
      unfold yOf
      rw [if_neg (not_le_of_lt' hn)]
    · have hpc6 : (stepN k6 R5).pc = P.ldy2 := by
        have e := A6.pc
        simpa [cAt, hn] using e
      have x6 : (stepN k6 R5).ram.get! P.xs = amountOf P R := (W6 _ (by simp) (lt_xs F)).trans x5
      have G0 : At E {cLdy2 P (amountOf P R) with s := (stepN k6 R5).s} (stepN k6 R5) :=
        mkAt A6.good hpc6 (kat x6) (fun _ h => by cases h) (fun _ h => by cases h)
      obtain ⟨k7, _, A7, y7, W7, C7⟩ := piece0Y_spec (F.ldy2 _) G0
      refine ⟨stepN k7 (stepN k6 R5), S6.trans (seg_of A7.s W7 C7) (fun i hi => ⟨hi, mem_w hi (by simp) (by simp) pos_in stk_in⟩), A7.good, A7.pc, ?_⟩
      rw [y7]
      unfold yOf
      rw [if_pos (le_of_not_lt' hn)]
  obtain ⟨Rs, Ss, gs, pcs, ys2⟩ := hYS
  -- the scroll
  have lxs : Rs.ram.get! P.lx = R.ram.get! P.lx := by
    obtain ⟨_, _, _, _, w⟩ := Ss
    exact w _ (by simp [kw]) (lt_lx F)
  have lps : Rs.ram.get! P.lp = R.ram.get! P.lp := by
    obtain ⟨_, _, _, _, w⟩ := Ss
    exact w _ (by simp [kw]) (lt_lp F)
  have H0 : At E {cScr P (R.ram.get! P.lx) with s := Rs.s} Rs :=
    mkAt gs pcs (kat lxs) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨k8, _, A8, _, W8, C8⟩ := ScreenClamp.pieceY_spec (F.scr _ _) H0 rfl
  generalize hR8 : stepN k8 Rs = R8 at A8 W8
  have S8 : Seg E (posW P ++ stk2 R.s) R R8 :=
    Ss.trans ⟨k8, hR8, C8, A8.s, W8⟩ (fun i hi => by
      rcases List.mem_append.1 hi with h1 | h1
      · exact ⟨List.mem_append_left _ (List.mem_append_right _ h1), pos_in i h1⟩
      · exact ⟨List.mem_append_right _ h1, stk_in i h1⟩)
  have s8 : R8.s = R.s := by obtain ⟨_, _, _, e, _⟩ := S8; exact e
  have lx8 : R8.ram.get! P.lx = (adcC (R.ram.get! P.lx) Rs.y false).1 := A8.K _ (List.mem_singleton.2 rfl)
  have lp8 : R8.ram.get! P.lp = R.ram.get! P.lp := (W8 _ (by simp) (lt_lp F)).trans lps
  -- the page and the screen's right edge
  have I0 : At E (cPg P R8.s (R.ram.get! P.lp) (adcC (R.ram.get! P.lx) Rs.y false).2) R8 :=
    mkAt A8.good A8.pc (kat lp8) (fun _ h => by cases h) (fun b hb => by cases hb; exact A8.cf _ rfl)
  obtain ⟨k9, _, A9, W9, _, C9⟩ := piece_spec (F.pg _ _ _) I0
  generalize hR9 : stepN k9 R8 = R9 at A9 W9
  have s9 : R9.s = R8.s := A9.s
  have S9 : Seg E (posW P ++ stk2 R.s) R R9 :=
    S8.trans ⟨k9, hR9, C9, s9, W9⟩ (fun i hi => by
      refine ⟨hi, ?_⟩
      rw [s8]
      rcases List.mem_append.1 hi with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
      · exact List.mem_append_right _ h1)
  have lp9 : R9.ram.get! P.lp = (adcC (R.ram.get! P.lp) 0 (adcC (R.ram.get! P.lx) Rs.y false).2).1 := A9.K _ (List.mem_singleton.2 rfl)
  have lx9 : R9.ram.get! P.lx = (adcC (R.ram.get! P.lx) Rs.y false).1 := (W9 _ (by simp) (lt_lx F)).trans lx8
  refine finishX F S9 (fun i hi => List.mem_append_left _ hi) (fun i hi => List.mem_append_right _ hi) A9.good A9.pc (Or.inr ⟨⟨?_, ?_, ?_, hx⟩, ?_⟩)
  · exact hv
  · exact le_of_not_lt' hw
  · exact ht
  · unfold left16
    rw [lp9, lx9, left_add, ys2]


/-- **The scroll's rule, exactly**, with the check on the ROM -/
theorem scroll_exact {sy : Syms} {m0 : Machine} (hc : ScrollRule.check sy m0 = true) {R : Machine} (hg : Good (Rom.of m0) R) (hpc : R.pc = (places sy m0).entry) :
    ∃ k, EndsX (Rom.of m0) (places sy m0) R (stepN k R) ∧ InFrameN (Rom.of m0) R k :=
  scroll_exact_of (facts_of_check hc) hg hpc

theorem scroll_callX {sy : Syms} {m0 : Machine} (hc : ScrollRule.check sy m0 = true) {Q : Machine} (hg : Good (Rom.of m0) Q) (hpc : Q.pc = sy.PlayerSubs) :
    ∃ k, Good (Rom.of m0) (stepN k Q) ∧ (stepN k Q).pc = sy.PlayerSubs + 3 ∧ (stepN k Q).s = Q.s ∧
      ((¬ Allows (places sy m0) Q ∧ left16 (places sy m0) (stepN k Q) = left16 (places sy m0) Q) ∨
        (Allows (places sy m0) Q ∧ left16 (places sy m0) (stepN k Q) = (left16 (places sy m0) Q + (yOf (places sy m0) Q).toNat) % 65536)) ∧
      InFrameN (Rom.of m0) Q k := by
  have F := facts_of_check hc
  have hsub : (places sy m0).subs = sy.PlayerSubs := rfl
  rw [← hsub] at hpc ⊢
  generalize Rom.of m0 = E at F hg ⊢
  generalize places sy m0 = P at F hpc ⊢
  -- the call
  have J0 : At E (cAtS P.subs Q.s) Q := mkAt hg hpc (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  obtain ⟨k1, _, A1, W1, _, C1⟩ := piece_spec (F.jsr Q.s) J0
  generalize hR1 : stepN k1 Q = R1 at A1 W1
  have s1 : R1.s = Q.s - 1 - 1 := A1.s
  have hi1 : R1.ram.get! (stkI Q.s) = retHi P := A1.K (stkI Q.s, retHi P) (by simp)
  have lo1 : R1.ram.get! (stkI (Q.s - 1)) = retLo P := A1.K (stkI (Q.s - 1), retLo P) (by simp)
  -- the scroll and the clamp's call
  obtain ⟨k2, ⟨g2, pc2, s2, _, st2, L2⟩, C2⟩ := scroll_exact_of F A1.good A1.pc
  generalize hR2 : stepN k2 R1 = R2 at g2 pc2 s2 st2 L2
  have lo2 : R2.ram.get! (stkI (R2.s + 1)) = retLo P := by
    rw [s2, s1, sub2_add1]
    have e := st2 (stkI (R1.s + 1)) (by simp [stk2])
    rw [s1, sub2_add1] at e
    rw [e, lo1]
  have hi2 : R2.ram.get! (stkI (R2.s + 1 + 1)) = retHi P := by
    rw [s2, s1, sub2_add2]
    have e := st2 (stkI (R1.s + 1 + 1)) (by simp [stk2])
    rw [s1, sub2_add2] at e
    rw [e, hi1]
  -- the clamp, up to the return
  have T0 : At E { pc := P.chk, s := R2.s, K := [(stkI (R2.s + 1), retLo P), (stkI (R2.s + 1 + 1), retHi P)] } R2 := by
    refine mkAt g2 pc2 ?_ (fun _ h => by cases h) (fun _ h => by cases h)
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact lo2
    · rw [List.mem_singleton.1 hq]
      exact hi2
  obtain ⟨k3, _, A3, W3, _, C3⟩ := piece_spec (F.tail R2.s) T0
  have s3 : (stepN k3 R2).s = Q.s := by
    rw [A3.s]
    show R2.s + 1 + 1 = Q.s
    rw [s2, s1, sub2_add2]
  have lx3 : (stepN k3 R2).ram.get! P.lx = R2.ram.get! P.lx := W3 _ (by simp) (lt_lx F)
  have lp3 : (stepN k3 R2).ram.get! P.lp = R2.ram.get! P.lp := W3 _ (by simp) (lt_lp F)
  have L3 : left16 P (stepN k3 R2) = left16 P R2 := by unfold left16; rw [lx3, lp3]
  have L1 : left16 P R1 = left16 P Q := by
    unfold left16
    rw [W1 _ (by simp) (lt_lx F), W1 _ (by simp) (lt_lp F)]
  have k1' : ∀ i ∈ [P.xs, P.plat, P.lockB, P.pfs, P.sideB], R1.ram.get! i = Q.ram.get! i := fun i hi =>
    W1 i (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))) (F.lt i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢; rcases hi with h | h | h | h | h <;> simp [h]))
  have hA : amountOf P R1 = amountOf P Q := by unfold amountOf; rw [k1' _ (by simp), k1' _ (by simp)]
  have hAl : Allows P R1 ↔ Allows P Q := by
    unfold Allows
    rw [k1' P.lockB (by simp), k1' P.pfs (by simp), k1' P.sideB (by simp), hA]
  have hY : yOf P R1 = yOf P Q := by
    unfold yOf
    rw [k1' P.pfs (by simp), hA]
  refine ⟨k1 + (k2 + k3), ?_⟩
  have eq : stepN (k1 + (k2 + k3)) Q = stepN k3 R2 := by rw [stepN_add, hR1, stepN_add, hR2]
  rw [eq]
  refine ⟨A3.good, A3.pc, s3, ?_, InFrameN.add' C1 hR1 (InFrameN.add' C2 hR2 C3)⟩
  rw [L3, ← L1]
  rcases L2 with ⟨hn, h⟩ | ⟨ha, hy⟩
  · exact Or.inl ⟨fun h2 => hn (hAl.2 h2), h⟩
  · exact Or.inr ⟨hAl.1 ha, by rw [hy, hY]⟩

end Scroll

end Smbrta.StopParts
