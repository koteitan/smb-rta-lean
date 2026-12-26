import Theorems.PushPlatform
import Theorems.RightEdge

/-!
# Above ground: the clamp after the scroll handler runs only in the last pixels of the screen

Round 43 (`PushCancel`) asks the field `SurfaceFrames.Moves.stop` only on frames with `PushCancel.Undo`: after the scroll handler's call `Q` the clamp at the
screen's edge runs, or the push runs again after a call of it that moved him. Here the first case is narrowed to a condition on `Q`: on such a frame, where at
`Q` he is right of the screen's left edge, he is there at least `256 − amt₁` px right of it (`amt₁` is the right clamp's amount, read from the ROM), that is in
the last `amt₁` px of the screen or beyond it (`UndoP`). The second case is narrowed in `PushPlatform`: the second push comes from the platforms' side
collision (`PushPlatform.UndoQ`); `UndoP` joins both.

The steps:

* the routine of the offscreen bits comes to the clamp's entry only at its end, when its choice `ClampSide.selM` is a clamp, and the scroll's part before it
  does not come there (round 44: the pieces of `ClampSide.chk_run` and `RightEdge.scroll_relA` stop at the clamp's entry too, `ClampSide.InFrameA`);
* after the scroll handler returns, the call is closed: at the instruction after the call the stack is that of `Q`, which is the stack of the player's routine
  (`stack_q`, a walk of `AfterKeep`'s first part whose end asks that stack), so no clamp's entry comes (`PositionOrder`: at the clamp's entry the call is open);
* on this ROM the routine chooses a clamp only when the right edge minus his pixel is below `amt₁` or at least 255 (`selCheck`), and with the right edge 255 px
  right of the left edge this gives the bound (`far_of_sel`).

The frame's part is `SurfaceFrames.OnFrames.clampFarAt`. No game data. Page: `1-1/e-2-10-3-33-ClampPlace.md`.
-/

namespace Smbrta.ClampPlace

open PipeTransition (frame)
open PipeTransitionAll (go)
open TaintRun
open PipeEntryRule (trace)
open FrameModel (Rom stepN)

variable {sy : Syms}

/-! ## The choice of the clamp, on the ROM -/

/-- **The check of the choice**: for every difference `d` of the right edge and his pixel the routine chooses no clamp, or `d` is below the right clamp's amount,
or at least 255; and the scroll handler's return instruction is not the clamp's entry. Round 49: and for the difference 255 (his pixel at the left edge) the
routine chooses the left clamp -/
def selCheckE (E : Rom) (P : ClampSide.Places) : Bool :=
  P.ret != P.entry && (List.range 65536).all (fun d => (ClampSide.selD E P d).isNone || decide (d < ClampSide.amt E P 1) || decide (255 ≤ d)) &&
    ClampSide.selD E P 255 == some 0

def selCheck (sy : Syms) (m0 : Machine) : Bool := selCheckE (Rom.of m0) (ClampSide.places sy m0)

theorem selCheck_parts {E : Rom} {P : ClampSide.Places} (h : selCheckE E P = true) :
    P.ret ≠ P.entry ∧ ∀ d, d < 65536 → (ClampSide.selD E P d).isSome → d < ClampSide.amt E P 1 ∨ 255 ≤ d := by
  unfold selCheckE at h
  obtain ⟨h, _⟩ := Bool.and_eq_true_iff.1 h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun d hd hs => ?_⟩
  rcases h.2 d hd with (h1 | h1) | h1
  · rw [Option.isNone_iff_eq_none] at h1
    rw [h1] at hs
    cases hs
  · exact Or.inl h1
  · exact Or.inr h1

/-- round 49: at the difference 255 the choice is the left clamp -/
theorem selCheck_255 {E : Rom} {P : ClampSide.Places} (h : selCheckE E P = true) : ClampSide.selD E P 255 = some 0 := by
  unfold selCheckE at h
  obtain ⟨_, h⟩ := Bool.and_eq_true_iff.1 h
  simpa only [beq_iff_eq] using h

/-- **The bound from the choice**: with the right edge 255 px right of the left edge (modulo 2¹⁶) and him right of the left edge, a choice of a clamp puts him at
least `256 − amt₁` px right of the left edge -/
theorem far_of_sel {E : Rom} {P : ClampSide.Places} (hs : selCheckE E P = true) {R : Machine} {t : UInt8}
    (hrel : ClampSide.edge16 P 1 R % 65536 = (ClampSide.edge16 P 0 R + 255) % 65536)
    (hsel : ClampSide.selM E P R = some t) (hlo : ClampSide.edge16 P 0 R < ClampSide.pix16 P R) :
    ClampSide.edge16 P 0 R + 256 ≤ ClampSide.pix16 P R + ClampSide.amt E P 1 := by
  rw [ClampSide.selM_rel R hrel] at hsel
  have hd : (ClampSide.edge16 P 1 R + 65536 - ClampSide.pix16 P R) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have h := (selCheck_parts hs).2 _ hd (by rw [hsel]; rfl)
  have h1 := ClampSide.edge16_lt P 1 R
  have h0 := ClampSide.edge16_lt P 0 R
  have hp := ClampSide.pix16_lt P R
  omega

/-! ## The stack at the scroll handler's call -/

/-- what the first walk of `AfterKeep` asks at the scroll handler's call: the stack of the player's routine -/
def atS (sy : Syms) (m0 : Machine) (B : AS) : Bool := B.s == FrameModel.ctrlStack sy m0

/-- the walk of the pause bit up to the cut, then the first walk of `AfterKeep` to the scroll handler's call, with `atS` there -/
def cfgPS (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => AfterKeep.walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atS sy m0) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check of the stack**: the walks of `PushCancel.checkX` up to the scroll handler's call, which there ask the stack of the player's routine -/
def stackCheck (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  CtrlKeep.ctrlCheck1 (cfgPS sy m0 v q C1) && C1.t.all (AfterKeep.walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atS sy m0) FrameKeep.fuelK)

section
variable {m0 : Machine}

/-- **At the scroll handler's call the stack is that of the player's routine** (`FrameModel.ctrlStack`): the frame in control comes to the scroll handler's call
`PlayerSubs` after its arrival at the player's routine, at a first instruction `kq`, and there the stack is the player's routine's. The hypotheses are those of
`PushCancel.keep_x` -/
theorem stack_q (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hr : stackCheck sy m0 v = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      (trace m i kq).s = FrameModel.ctrlStack sy m0 := by
  simp only [stackCheck, Bool.and_eq_true] at hr
  obtain ⟨hp1, hp2⟩ := hr
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2
  generalize AfterKeep.q1Search sy m0 v cuts = P at hp1 hp2
  rcases CtrlKeep.cut_or_end2 (C := cfgPS sy m0 v q (AfterKeep.q1Cfg sy m0 v P))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : AfterKeep.walkQ1 (AfterKeep.q1Cfg sy m0 v P) (FrameKeep.ctlI sy) sy.PlayerSubs (atS sy m0) FrameKeep.fuelK
        (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, _, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hcl hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, ?_⟩
    have e : Bq.s = FrameModel.ctrlStack sy m0 := by simpa [atS] using hatq
    rw [hsq.s, e]
  · exact absurd harr (hno n₀ hf0)

end

/-! ## The frames that `Moves.stop` still asks -/

/-- **What the frame does after the scroll handler's call `k` that can undo a push, narrowed** (round 44): the clamp runs and at `k` he is at least
`256 − amt₁` px right of the screen's left edge (`amt₁` the right clamp's amount, read from the ROM), or after a call of the push that moved him the push runs
again from the platforms' side collision (its return is the instruction after `SideC`). The first part is `PushCancel.Undo`'s first part with the place at `k`;
the second is `PushPlatform.UndoQ`'s second part. -/
def UndoP (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  ((∃ n, k ≤ n ∧ (trace M i n).frame = M.frame ∧ (trace M i n).pc = (ScreenClamp.places sy m0).entry) ∧
    ScrollRule.left16 (ScrollRule.places sy m0) (trace M i k) + 256 ≤
      EdgeStep.pixel16 sy (trace M i k) + ClampSide.amt (Rom.of m0) (ClampSide.places sy m0) 1) ∨
  (∃ n₁ n₂, k ≤ n₁ ∧ n₁ < n₂ ∧ (trace M i n₂).frame = M.frame ∧ (trace M i n₁).pc = sy.ImpedePlayerMove ∧ (trace M i n₂).pc = sy.ImpedePlayerMove ∧
    ImpedePosition.pushes ((trace M i n₁).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace M i n₁) sy.Player_X_Speed) = true ∧
    ImpedePosition.returnPc (trace M i n₂) = PushPlatform.platRet sy)

/-- `PushPlatform.UndoQ` with the place of its first part gives `UndoP` -/
theorem undoP_of {m0 M : Machine} {i : UInt8} {k : Nat} (h : PushPlatform.UndoQ sy m0 M i k)
    (hfar : (∃ n, k ≤ n ∧ (trace M i n).frame = M.frame ∧ (trace M i n).pc = (ScreenClamp.places sy m0).entry) →
      ScrollRule.left16 (ScrollRule.places sy m0) (trace M i k) + 256 ≤
        EdgeStep.pixel16 sy (trace M i k) + ClampSide.amt (Rom.of m0) (ClampSide.places sy m0) 1) :
    UndoP sy m0 M i k := by
  rcases h with h | h
  · exact Or.inl ⟨h, hfar h⟩
  · exact Or.inr h

/-! ## One frame -/

section Frame
variable {m0 : Machine}

theorem facts_all (hc : ClampSide.checkAll sy m0 = true) : ClampSide.Facts (Rom.of m0) (ClampSide.places sy m0) := by
  unfold ClampSide.checkAll at hc
  simp only [Bool.and_eq_true] at hc
  exact ClampSide.facts_of_check hc.1.1.1

/-- the left edge of `ScrollRule` is the edge `0` of `ClampSide` -/
theorem left_eq (X : Machine) : ScrollRule.left16 (ScrollRule.places sy m0) X = ClampSide.edge16 (ClampSide.places sy m0) 0 X := by
  unfold ScrollRule.left16 ClampSide.edge16
  rw [ClampSide.eX_zero, ClampSide.eP_zero]
  rfl

/-- the left edge is read from the bytes of `EdgeStep.eI` -/
theorem left_of_eI {a b : Machine} (h : ∀ x ∈ EdgeStep.eI sy m0, a.ram.get! x = b.ram.get! x) :
    ScrollRule.left16 (ScrollRule.places sy m0) a = ScrollRule.left16 (ScrollRule.places sy m0) b := by
  have hx0 : ((ScreenClamp.places sy m0).edgeX &&& 0x7FF).toNat ∈ EdgeStep.eI sy m0 := List.mem_cons_self
  have hp0 : ((ScreenClamp.places sy m0).edgeP &&& 0x7FF).toNat ∈ EdgeStep.eI sy m0 := List.mem_cons_of_mem _ List.mem_cons_self
  show (a.ram.get! ((ScreenClamp.places sy m0).edgeP &&& 0x7FF).toNat).toNat * 256 + (a.ram.get! ((ScreenClamp.places sy m0).edgeX &&& 0x7FF).toNat).toNat =
    (b.ram.get! ((ScreenClamp.places sy m0).edgeP &&& 0x7FF).toNat).toNat * 256 + (b.ram.get! ((ScreenClamp.places sy m0).edgeX &&& 0x7FF).toNat).toNat
  rw [h _ hx0, h _ hp0]

/-- **On a frame in control where the clamp runs after the scroll handler's call `k`, and he is right of the screen's left edge at `k`, he is there at least
`256 − amt₁` px right of the left edge** (`amt₁` the right clamp's amount, read from the ROM). The hypotheses: those of `PositionWriters.writers_end` and the time
of each instruction; `k` is the frame's only scroll handler's call after the arrival (`hone`); `Good` at `k`; after `k` no instruction of the frame is a cut of
`EdgeStep.keep_r` (`hpos`, from the field `posW`); at `k` the right edge is the left edge plus 255 px (`hrel`), `EdgeStep.NearX` holds and the platforms'
force on the scroll is 0. The proof:

* the scroll's part comes to the routine of the offscreen bits at `Q₂`, and the routine to the clamp's entry (when it chooses a clamp) or to the scroll handler's
  return instruction, and no step before is at the clamp's entry (`RightEdge.scroll_relA`, `ClampSide.chk_run`);
* when it chooses no clamp: the return is not the clamp's entry (`selCheck`), and after it the stack is that of `k`, which is the player's routine's
  (`stack_q`), so the scroll handler's call is not open there (`PositionWriters.Ph0`); a clamp's entry later in the frame has the call open
  (`PositionWriters.AtW.phC`), and so has every machine back to the one after `k` (`PositionOrder.ph_down`): no clamp's entry after `k`;
* when it chooses a clamp: the left edge at `Q₂` is that of `k` or moved right by `Y ≤ X` with the scroll allowed (`ScrollRule.scroll_call`; both come to the
  instruction after the call, where the edge is that of the frame's end: `EdgeStep.keep_r`); with `NearX` he is still right of it at `Q₂`, and
  `far_of_sel` gives the bound at `Q₂`, so at `k`. -/
theorem far_frame (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hpk : PositionKeep.pCheck sy m0 v = true) (her : EdgeStep.rCheck sy m0 v = true)
    (hrc : RightEdge.check sy m0 = true) (hcs : ClampSide.checkAll sy m0 = true) (hsr : ScrollRule.check sy m0 = true)
    (hsel : selCheck sy m0 = true) (hstk : stackCheck sy m0 v = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (time : ∀ j, (trace m i j).pc ≠ sy.EndlessLoop → (trace m i j).fdot ≤ dotsPerFrame - 64)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hfk : (trace m i k).frame = m.frame)
    (hone : ∀ j, n₀ ≤ j → (trace m i j).pc = sy.PlayerSubs → j = k) (hgQ : FrameModel.Good (Rom.of m0) (trace m i k))
    (hpos : ∀ n, k ≤ n → (trace m i n).frame = m.frame → EdgeStep.cutPos sy m0 (trace m i n).pc = false)
    (hrel : RightEdge.Rel (ClampSide.places sy m0) (trace m i k)) (hnear : EdgeStep.NearX sy (ScrollRule.places sy m0) (trace m i k))
    (hplat : (trace m i k).ram.get! (ScrollRule.places sy m0).plat = 0)
    (hl : ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k) < EdgeStep.pixel16 sy (trace m i k))
    (hcn : ∃ n, k ≤ n ∧ (trace m i n).frame = m.frame ∧ (trace m i n).pc = (ScreenClamp.places sy m0).entry) :
    ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k) + 256 ≤
      EdgeStep.pixel16 sy (trace m i k) + ClampSide.amt (Rom.of m0) (ClampSide.places sy m0) 1 := by
  obtain ⟨hw0, _, hscc, _, hidle⟩ := PositionKeep.pCheck_parts hpk
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hH : ∀ x ∈ EdgeStep.eI sy m0, ∀ n, FrameKeep.CleanK (AfterKeep.guardH sy m0 x) (FrameKeep.spotOf sy m0).store (trace m i n) :=
    fun x hx n => EdgeStep.cleanH_of_E hx (hcl n)
  -- the edge's bytes from the instruction after the scroll handler's call to the frame's end
  obtain ⟨kq, hkq, hqq, _, _, HR⟩ := EdgeStep.keep_r hc her h0 hclF hH hx hv harr hf0 hfirst
  have ekq : kq = k := hone kq (Nat.le_of_lt hkq) hqq
  rw [ekq] at HR
  have HR' := HR hpos
  -- the stack at `k` is that of the player's routine
  obtain ⟨ks, hks, hqs, _, _, hss⟩ := stack_q hc hstk h0 hclF hx hv harr hf0 hfirst
  have eks : ks = k := hone ks (Nat.le_of_lt hks) hqs
  rw [eks] at hss
  have F := facts_all hcs
  have FC := ScreenClamp.facts_of_check hscc
  -- the scroll's part, up to the routine of the offscreen bits `Q₂`
  obtain ⟨k2, g2, pc2, s2, hi2, lo2, pw2, _, C2, rel2⟩ := RightEdge.scroll_relA hrc hgQ hpc
  have hR2 := rel2 hrel
  have tr2 := FrameModel.trace_inFrame hidle hfk C2.1 time k2 (Nat.le_refl _)
  -- the routine of the offscreen bits, up to the clamp's entry or the return
  obtain ⟨k4, g4, E4, _, C4⟩ := ClampSide.chk_run F g2 pc2
  have C24 : FrameModel.InFrameN (Rom.of m0) (trace m i k) (k2 + k4) := FrameModel.InFrameN.add' C2.1 rfl C4.1
  have tr4 := FrameModel.trace_inFrame hidle hfk C24 time (k2 + k4) (Nat.le_refl _)
  rw [FrameModel.stepN_add] at tr4
  -- the clamp's entry `n` of the frame comes at the end of `chk_run` or later
  obtain ⟨n, hkn, hfn, hpn⟩ := hcn
  have hn4 : k + (k2 + k4) ≤ n := by
    rcases Nat.lt_or_ge n (k + (k2 + k4)) with h | h
    · exfalso
      rcases Nat.lt_or_ge n (k + k2) with h' | h'
      · have t := FrameModel.trace_inFrame hidle hfk C2.1 time (n - k) (by omega)
        rw [show k + (n - k) = n by omega] at t
        exact C2.2 (n - k) (by omega) (by rw [← t.1]; exact hpn)
      · have t := FrameModel.trace_inFrame hidle hfk C24 time (n - k) (by omega)
        rw [show k + (n - k) = n by omega, show n - k = k2 + (n - k - k2) by omega, FrameModel.stepN_add] at t
        exact C4.2 (n - k - k2) (by omega) (by rw [← t.1]; exact hpn)
    · exact h
  have m1 : (ClampSide.places sy m0).x = (ScrollRule.places sy m0).x := rfl
  have m2 : (ClampSide.places sy m0).page = (ScrollRule.places sy m0).page := rfl
  cases hs : ClampSide.selM (Rom.of m0) (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k)) with
  | none =>
    exfalso
    rw [hs] at E4
    obtain ⟨s4, pc4⟩ := E4
    have hne := (selCheck_parts hsel).1
    -- the return instruction is not the clamp's entry
    have hn5 : k + (k2 + k4) < n := by
      rcases Nat.eq_or_lt_of_le hn4 with e | e
      · exfalso
        rw [← e, tr4.1, pc4] at hpn
        exact hne hpn
      · exact e
    -- the return: one step, the stack two bytes up
    have hr1 : 0x8000 ≤ (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k))).pc := by rw [pc4]; exact FC.ret.1
    have hr2 : FrameModel.lookupOp ((Rom.of m0).b (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k))).pc) FrameModel.insList = some .rts := by
      rw [pc4]; exact FC.ret.2.1
    have hr3 : FrameModel.idleAt (Rom.of m0) (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k))).pc = false := by rw [pc4]; exact FC.ret.2.2
    obtain ⟨_, rs, _, _⟩ := FrameModel.step_rts g4 hr1 hr2 hr3
    have C5 : FrameModel.InFrameN (Rom.of m0) (trace m i k) (k2 + k4 + 1) := by
      refine FrameModel.InFrameN.add' C24 (FrameModel.stepN_add k2 k4 (trace m i k)) (fun j hj => ?_)
      have e : j = 0 := by omega
      subst e
      exact FrameModel.inFrame_rts g4 hr1 hr2 hr3
    have tr5 := FrameModel.trace_inFrame hidle hfk C5 time (k2 + k4 + 1) (Nat.le_refl _)
    rw [FrameModel.stepN_add, FrameModel.stepN_add] at tr5
    have e5 : (FrameModel.stepN 1 (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k)))).s = FrameModel.ctrlStack sy m0 := by
      rw [FrameModel.stepN_one, rs, s4, s2, ScrollRule.sub2_add2, hss]
    -- a clamp's entry after it has the scroll handler's call open, and so has the machine after the return
    have FW := PositionWriters.writers_end hc hw0 h0 hcl hx hv harr hf0 hfirst k hk hpc hfk
    have live : ∀ j, k ≤ j → j ≤ n → (trace m i j).frame = m.frame := by
      intro j hj1 hj2
      rcases FW.two j hj1 with h | h
      · exact h
      · exfalso
        have s1 : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by simp [h]
        have e := PipeEntryRule.trace_stop s1 (n - j)
        rw [show j + (n - j) = n by omega] at e
        rw [e, h] at hfn
        omega
    have hA := (FW.atW n hkn hfn).phC hpn
    have hd := PositionOrder.ph_down FW (n - (k + (k2 + k4 + 1))) n (by omega) live hA.1
    rw [show n - (n - (k + (k2 + k4 + 1))) = k + (k2 + k4 + 1) by omega, tr5.1] at hd
    have h1 := hd.1
    rw [e5] at h1
    omega
  | some t =>
    -- the clamp's choice at `Q₂` puts him far right of the left edge there (`far_of_sel`)
    have pq2 : ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k)) = ClampSide.pix16 (ClampSide.places sy m0) (trace m i k) := by
      unfold ClampSide.pix16
      rw [m1, m2, pw2 _ (by simp [ScrollRule.posW]), pw2 _ (by simp [ScrollRule.posW])]
    -- the left edge at `Q₂`: through the clamp and the return to the instruction after the call, where it is that of the frame's end
    obtain ⟨k3, g3, pc3, s3, we3, _, up3, _, _, C3⟩ := ClampSide.clamp_end hcs hscc g2 pc2
    have hq1 : 0x8000 ≤ (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).pc := by rw [pc3]; exact FC.ret.1
    have hq2 : FrameModel.lookupOp ((Rom.of m0).b (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).pc) FrameModel.insList = some .rts := by
      rw [pc3]; exact FC.ret.2.1
    have hq3 : FrameModel.idleAt (Rom.of m0) (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).pc = false := by rw [pc3]; exact FC.ret.2.2
    obtain ⟨rp3, _, rm3, _⟩ := FrameModel.step_rts g3 hq1 hq2 hq3
    have lo3 : (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).ram.get! (FrameModel.stkI ((FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).s + 1)) =
        (sy.PlayerSubs + 2).toUInt8 := by
      rw [s3, up3 _ (by simp), s2, ScrollRule.sub2_add1]
      exact lo2
    have hi3 : (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).ram.get! (FrameModel.stkI ((FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).s + 1 + 1)) =
        ((sy.PlayerSubs + 2) >>> 8).toUInt8 := by
      rw [s3, up3 _ (by simp), s2, ScrollRule.sub2_add2]
      exact hi2
    have pc6 : (FrameModel.stepN 1 (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k)))).pc = EdgeStep.rPc sy := by
      rw [FrameModel.stepN_one, rp3, lo3, hi3, RightEdge.bytes16, UInt16.add_assoc]
      rfl
    have C6 : FrameModel.InFrameN (Rom.of m0) (trace m i k) (k2 + k3 + 1) := by
      refine FrameModel.InFrameN.add' (FrameModel.InFrameN.add' C2.1 rfl C3) (FrameModel.stepN_add k2 k3 (trace m i k)) (fun j hj => ?_)
      have e : j = 0 := by omega
      subst e
      exact FrameModel.inFrame_rts g3 hq1 hq2 hq3
    have tr6 := FrameModel.trace_inFrame hidle hfk C6 time (k2 + k3 + 1) (Nat.le_refl _)
    rw [FrameModel.stepN_add, FrameModel.stepN_add] at tr6
    have eR6 := (HR' (k + (k2 + k3 + 1)) (by omega) (by rw [tr6.1]; exact pc6)).1
    -- the whole call, for the edge
    obtain ⟨k', _, pc', _, hl', C'⟩ := ScrollRule.scroll_call hsr hgQ hpc
    have tr' := FrameModel.trace_inFrame hidle hfk C' time k' (Nat.le_refl _)
    have hk' : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with e | e
      · exfalso
        subst e
        have e2 : sy.PlayerSubs = sy.PlayerSubs + 3 := hpc.symm.trans pc'
        have e3 := congrArg UInt16.toNat e2
        rw [UInt16.toNat_add] at e3
        have h3 : (3 : UInt16).toNat = 3 := rfl
        rw [h3] at e3
        have := sy.PlayerSubs.toNat_lt
        omega
      · exact e
    have eR' := (HR' (k + k') (by omega) (by rw [tr'.1]; exact pc')).1
    have L3 : ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))) =
        ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k2 (trace m i k)) := by
      unfold ClampSide.edge16
      rw [we3 _ (by simp [ClampSide.EW]), we3 _ (by simp [ClampSide.EW])]
    have L6 : ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN 1 (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k)))) =
        ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))) := by
      unfold ScrollRule.left16
      rw [FrameModel.stepN_one, rm3]
    have eL2 : ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k2 (trace m i k)) =
        ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k' (trace m i k)) := by
      rw [left_eq (FrameModel.stepN k2 (trace m i k)), ← L3, ← left_eq, ← L6, ← tr6.1, ← tr'.1]
      exact (left_of_eI eR6).symm.trans (left_of_eI eR')
    have hp16 := ClampSide.pix16_lt (ClampSide.places sy m0) (trace m i k)
    have ePix : EdgeStep.pixel16 sy (trace m i k) = ClampSide.pix16 (ClampSide.places sy m0) (trace m i k) := rfl
    rw [ePix] at hl ⊢
    -- with `NearX` the scroll does not take the edge past him
    have hL : ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k) ≤ ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k2 (trace m i k)) ∧
        ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k2 (trace m i k)) < ClampSide.pix16 (ClampSide.places sy m0) (trace m i k) := by
      rw [eL2]
      rcases hl' with h | ⟨ha, Y, hY, h⟩
      · rw [h]
        exact ⟨Nat.le_refl _, hl⟩
      · have hn : ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k) + ((trace m i k).ram.get! (ScrollRule.places sy m0).xs).toNat + 2 ≤
            ClampSide.pix16 (ClampSide.places sy m0) (trace m i k) := hnear ha
        have hA : ScrollRule.amountOf (ScrollRule.places sy m0) (trace m i k) = (trace m i k).ram.get! (ScrollRule.places sy m0).xs := by
          unfold ScrollRule.amountOf
          rw [hplat]
          exact UInt8.add_zero _
        rw [hA] at hY
        have hlt : ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k) + Y.toNat < 65536 := by omega
        rw [h, Nat.mod_eq_of_lt hlt]
        omega
    have hlo : ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k2 (trace m i k)) <
        ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k)) := by
      rw [← left_eq, pq2]
      exact hL.2
    have hb := far_of_sel hsel hR2 hs hlo
    rw [← left_eq, pq2] at hb
    omega


/-- round 49: **At the screen's left edge the clamp keeps his position**: on a frame in control (the hypotheses of `far_frame`, without `NearX`, the platforms'
force and the clamp's existence), when at the scroll handler's call `k` the scroll is not allowed (`ScrollRule.Allows`) and his pixel is the left edge's, at the
first clamp's entry `n` after `k` the clamp's target is his position. The proof: the left edge at the routine of the offscreen bits `Q₂` is that of `k` (as in
`far_frame`: through the clamp and the return to the instruction after the call, where it is that of the frame's end, which `ScrollRule.scroll_call` gives
without the scroll); the right edge is 255 px right of him, and on this ROM the routine then chooses the left clamp (`selCheck_255`), which comes to the clamp's
entry with `Y = 0` at the end of `ClampSide.chk_run`; no instruction before is at the clamp's entry, so this is `n`; the left clamp's amount is 0, and the edge
is his pixel. -/
theorem edge_frame (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hpk : PositionKeep.pCheck sy m0 v = true) (her : EdgeStep.rCheck sy m0 v = true)
    (hrc : RightEdge.check sy m0 = true) (hcs : ClampSide.checkAll sy m0 = true) (hsr : ScrollRule.check sy m0 = true)
    (hsel : selCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (time : ∀ j, (trace m i j).pc ≠ sy.EndlessLoop → (trace m i j).fdot ≤ dotsPerFrame - 64)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hfk : (trace m i k).frame = m.frame)
    (hone : ∀ j, n₀ ≤ j → (trace m i j).pc = sy.PlayerSubs → j = k) (hgQ : FrameModel.Good (Rom.of m0) (trace m i k))
    (hpos : ∀ n, k ≤ n → (trace m i n).frame = m.frame → EdgeStep.cutPos sy m0 (trace m i n).pc = false)
    (hrel : RightEdge.Rel (ClampSide.places sy m0) (trace m i k)) (hna : ¬ ScrollRule.Allows (ScrollRule.places sy m0) (trace m i k))
    (hl : EdgeStep.pixel16 sy (trace m i k) = ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k))
    {n : Nat} (hkn : k ≤ n) (hpn : (trace m i n).pc = (ScreenClamp.places sy m0).entry)
    (hfe : ∀ n', k ≤ n' → n' < n → (trace m i n').pc ≠ (ScreenClamp.places sy m0).entry) :
    ScreenClamp.target (Rom.of m0) (ScreenClamp.places sy m0) (trace m i n) (trace m i n).y = posP sy (trace m i n) := by
  obtain ⟨hw0, _, hscc, _, hidle⟩ := PositionKeep.pCheck_parts hpk
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hH : ∀ x ∈ EdgeStep.eI sy m0, ∀ n, FrameKeep.CleanK (AfterKeep.guardH sy m0 x) (FrameKeep.spotOf sy m0).store (trace m i n) :=
    fun x hx n => EdgeStep.cleanH_of_E hx (hcl n)
  -- the edge's bytes from the instruction after the scroll handler's call to the frame's end
  obtain ⟨kq, hkq, hqq, _, _, HR⟩ := EdgeStep.keep_r hc her h0 hclF hH hx hv harr hf0 hfirst
  have ekq : kq = k := hone kq (Nat.le_of_lt hkq) hqq
  rw [ekq] at HR
  have HR' := HR hpos
  have F := facts_all hcs
  have FC := ScreenClamp.facts_of_check hscc
  -- the scroll's part, up to the routine of the offscreen bits `Q₂`
  obtain ⟨k2, g2, pc2, s2, hi2, lo2, pw2, _, C2, rel2⟩ := RightEdge.scroll_relA hrc hgQ hpc
  have hR2 := rel2 hrel
  -- the routine of the offscreen bits, up to the clamp's entry or the return
  obtain ⟨k4, _, E4, W4, C4⟩ := ClampSide.chk_run F g2 pc2
  have C24 : FrameModel.InFrameN (Rom.of m0) (trace m i k) (k2 + k4) := FrameModel.InFrameN.add' C2.1 rfl C4.1
  have tr4 := FrameModel.trace_inFrame hidle hfk C24 time (k2 + k4) (Nat.le_refl _)
  rw [FrameModel.stepN_add] at tr4
  -- the clamp's entry `n` comes at the end of `chk_run` or later
  have hn4 : k + (k2 + k4) ≤ n := by
    rcases Nat.lt_or_ge n (k + (k2 + k4)) with h | h
    · exfalso
      rcases Nat.lt_or_ge n (k + k2) with h' | h'
      · have t := FrameModel.trace_inFrame hidle hfk C2.1 time (n - k) (by omega)
        rw [show k + (n - k) = n by omega] at t
        exact C2.2 (n - k) (by omega) (by rw [← t.1]; exact hpn)
      · have t := FrameModel.trace_inFrame hidle hfk C24 time (n - k) (by omega)
        rw [show k + (n - k) = n by omega, show n - k = k2 + (n - k - k2) by omega, FrameModel.stepN_add] at t
        exact C4.2 (n - k - k2) (by omega) (by rw [← t.1]; exact hpn)
    · exact h
  have m1 : (ClampSide.places sy m0).x = (ScrollRule.places sy m0).x := rfl
  have m2 : (ClampSide.places sy m0).page = (ScrollRule.places sy m0).page := rfl
  have pq2 : ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k)) = ClampSide.pix16 (ClampSide.places sy m0) (trace m i k) := by
    unfold ClampSide.pix16
    rw [m1, m2, pw2 _ (by simp [ScrollRule.posW]), pw2 _ (by simp [ScrollRule.posW])]
  -- the left edge at `Q₂`: through the clamp and the return to the instruction after the call, where it is that of the frame's end
  obtain ⟨k3, g3, pc3, s3, we3, _, up3, _, _, C3⟩ := ClampSide.clamp_end hcs hscc g2 pc2
  have hq1 : 0x8000 ≤ (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).pc := by rw [pc3]; exact FC.ret.1
  have hq2 : FrameModel.lookupOp ((Rom.of m0).b (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).pc) FrameModel.insList = some .rts := by
    rw [pc3]; exact FC.ret.2.1
  have hq3 : FrameModel.idleAt (Rom.of m0) (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).pc = false := by rw [pc3]; exact FC.ret.2.2
  obtain ⟨rp3, _, rm3, _⟩ := FrameModel.step_rts g3 hq1 hq2 hq3
  have lo3 : (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).ram.get! (FrameModel.stkI ((FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).s + 1)) =
      (sy.PlayerSubs + 2).toUInt8 := by
    rw [s3, up3 _ (by simp), s2, ScrollRule.sub2_add1]
    exact lo2
  have hi3 : (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).ram.get! (FrameModel.stkI ((FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))).s + 1 + 1)) =
      ((sy.PlayerSubs + 2) >>> 8).toUInt8 := by
    rw [s3, up3 _ (by simp), s2, ScrollRule.sub2_add2]
    exact hi2
  have pc6 : (FrameModel.stepN 1 (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k)))).pc = EdgeStep.rPc sy := by
    rw [FrameModel.stepN_one, rp3, lo3, hi3, RightEdge.bytes16, UInt16.add_assoc]
    rfl
  have C6 : FrameModel.InFrameN (Rom.of m0) (trace m i k) (k2 + k3 + 1) := by
    refine FrameModel.InFrameN.add' (FrameModel.InFrameN.add' C2.1 rfl C3) (FrameModel.stepN_add k2 k3 (trace m i k)) (fun j hj => ?_)
    have e : j = 0 := by omega
    subst e
    exact FrameModel.inFrame_rts g3 hq1 hq2 hq3
  have tr6 := FrameModel.trace_inFrame hidle hfk C6 time (k2 + k3 + 1) (Nat.le_refl _)
  rw [FrameModel.stepN_add, FrameModel.stepN_add] at tr6
  have eR6 := (HR' (k + (k2 + k3 + 1)) (by omega) (by rw [tr6.1]; exact pc6)).1
  -- the whole call, for the edge
  obtain ⟨k', _, pc', _, hl', C'⟩ := ScrollRule.scroll_call hsr hgQ hpc
  have tr' := FrameModel.trace_inFrame hidle hfk C' time k' (Nat.le_refl _)
  have hk' : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with e | e
    · exfalso
      subst e
      have e2 : sy.PlayerSubs = sy.PlayerSubs + 3 := hpc.symm.trans pc'
      have e3 := congrArg UInt16.toNat e2
      rw [UInt16.toNat_add] at e3
      have h3 : (3 : UInt16).toNat = 3 := rfl
      rw [h3] at e3
      have := sy.PlayerSubs.toNat_lt
      omega
    · exact e
  have eR' := (HR' (k + k') (by omega) (by rw [tr'.1]; exact pc')).1
  have L3 : ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))) =
      ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k2 (trace m i k)) := by
    unfold ClampSide.edge16
    rw [we3 _ (by simp [ClampSide.EW]), we3 _ (by simp [ClampSide.EW])]
  have L6 : ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN 1 (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k)))) =
      ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k3 (FrameModel.stepN k2 (trace m i k))) := by
    unfold ScrollRule.left16
    rw [FrameModel.stepN_one, rm3]
  have eL2 : ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k2 (trace m i k)) =
      ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k' (trace m i k)) := by
    rw [left_eq (FrameModel.stepN k2 (trace m i k)), ← L3, ← left_eq, ← L6, ← tr6.1, ← tr'.1]
    exact (left_of_eI eR6).symm.trans (left_of_eI eR')
  -- without the scroll the left edge at `Q₂` is that of `k`, so it is his pixel
  have eL : ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k2 (trace m i k)) = ScrollRule.left16 (ScrollRule.places sy m0) (trace m i k) := by
    rw [eL2]
    rcases hl' with h | ⟨ha, _⟩
    · exact h
    · exact absurd ha hna
  have ePix : EdgeStep.pixel16 sy (trace m i k) = ClampSide.pix16 (ClampSide.places sy m0) (trace m i k) := rfl
  have hlo : ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k2 (trace m i k)) =
      ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k)) := by
    rw [← left_eq, eL, pq2, ← ePix, hl]
  -- the choice is the left clamp
  have hs0 : ClampSide.selM (Rom.of m0) (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k)) = some 0 := by
    rw [ClampSide.selM_rel _ hR2]
    have b1 := ClampSide.edge16_lt (ClampSide.places sy m0) 1 (FrameModel.stepN k2 (trace m i k))
    have b0 := ClampSide.edge16_lt (ClampSide.places sy m0) 0 (FrameModel.stepN k2 (trace m i k))
    have e : (ClampSide.edge16 (ClampSide.places sy m0) 1 (FrameModel.stepN k2 (trace m i k)) + 65536 -
        ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN k2 (trace m i k))) % 65536 = 255 := by
      have hR2' : ClampSide.edge16 (ClampSide.places sy m0) 1 (FrameModel.stepN k2 (trace m i k)) % 65536 =
          (ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k2 (trace m i k)) + 255) % 65536 := hR2
      omega
    rw [e]
    exact selCheck_255 hsel
  rw [hs0] at E4
  obtain ⟨_, pc4, y4⟩ := E4
  -- `n` is that entry
  have en : n = k + (k2 + k4) := by
    rcases Nat.eq_or_lt_of_le hn4 with e | e
    · exact e.symm
    · exact absurd (by rw [tr4.1]; exact pc4) (hfe _ (by omega) e)
  subst en
  rw [tr4.1, y4]
  -- the left clamp's target is the left edge, his pixel
  have w1 : ∀ x ∈ ClampSide.W0 (ClampSide.places sy m0), (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k))).ram.get! x =
      (FrameModel.stepN k2 (trace m i k)).ram.get! x := fun x hx => W4 x (List.mem_append_left _ hx)
  have hE : ClampSide.edge16 (ClampSide.places sy m0) 0 (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k))) =
      ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k))) := by
    unfold ClampSide.edge16 ClampSide.pix16
    rw [w1 _ (by simp [ClampSide.W0]), w1 _ (by simp [ClampSide.W0]), w1 _ (by simp [ClampSide.W0]), w1 _ (by simp [ClampSide.W0])]
    exact hlo
  have ha0 := (PositionWriters.wCheck_facts hw0).2.1
  generalize FrameModel.stepN k4 (FrameModel.stepN k2 (trace m i k)) = R at hE
  unfold ScreenClamp.target
  rw [ha0, FrameModel.posP_eq]
  unfold ClampSide.edge16 ClampSide.pix16 at hE
  have z : ((0 : UInt8).toNat : Int) = 0 := rfl
  rw [z]
  have p1 : (ClampSide.places sy m0).page = FrameModel.I sy.Player_PageLoc := rfl
  have p2 : (ClampSide.places sy m0).x = FrameModel.I sy.Player_X_Position := rfl
  rw [p1, p2, ClampSide.eP_zero, ClampSide.eX_zero] at hE
  have q1 : (ClampSide.places sy m0).edgeP = (ScreenClamp.places sy m0).edgeP := rfl
  have q2 : (ClampSide.places sy m0).edgeX = (ScreenClamp.places sy m0).edgeX := rfl
  rw [q1, q2] at hE
  have f1 : R.ram.get! (ScreenClamp.places sy m0).frac = peek R sy.SprObject_X_MoveForce := rfl
  have g1 : peek R ((ScreenClamp.places sy m0).edgeP + (0 : UInt8).toUInt16) = R.ram.get! (FrameModel.I (ScreenClamp.places sy m0).edgeP) := by
    show R.ram.get! (FrameModel.I ((ScreenClamp.places sy m0).edgeP + (0 : UInt8).toUInt16)) = _
    simp
  have g2 : peek R ((ScreenClamp.places sy m0).edgeX + (0 : UInt8).toUInt16) = R.ram.get! (FrameModel.I (ScreenClamp.places sy m0).edgeX) := by
    show R.ram.get! (FrameModel.I ((ScreenClamp.places sy m0).edgeX + (0 : UInt8).toUInt16)) = _
    simp
  have g3 : peek R sy.Player_PageLoc = R.ram.get! (FrameModel.I sy.Player_PageLoc) := rfl
  have g4 : peek R sy.Player_X_Position = R.ram.get! (FrameModel.I sy.Player_X_Position) := rfl
  rw [f1, g1, g2, g3, g4]
  unfold FrameModel.posOf
  omega

end Frame

end Smbrta.ClampPlace
