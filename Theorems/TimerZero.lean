import Theorems.SurfaceFrames
import Theorems.PhaseFrame

/-!
# The master timer control stays 0 on every frame in control

The master timer control (`TimerControl`) stops the frame timers while it is not 0. The program writes it by its address in four places: the timers' routine of the
NMI decrements it when it is not 0; the routine that starts an injury, a death or a change of size sets it (on the same path as a store of the routine byte);
the routine that ends such a task clears it; the start of a new game clears it. Here three walks of TaintRun's abstract machine show that a frame in control that
starts with it 0 ends with it 0:

* walk 1, from the frame's start to the first arrival at the player's routine (the cut of `CtrlKeep`), or to the end of a frame that does not come there: the
  walk of `CtrlKeep` that follows the byte, from starts on which the byte is known to be 0 (`startT`), with its own table (`tableT`). With the byte known 0,
  the timers' routine takes the branch that does not decrement it. The walk of `CtrlKeep` from starts that do not know it fails there (round 38).
* walk 2, from the player's routine to the scroll handler's call: the walk of `PlaceKeep` that follows the byte (as `AreaInv.keep_subsI` for the four offsets).
* walk 3, from the scroll handler's call to the frame's end: the walk of `AreaInv` (the castle's split, `MissA`, `StairIn`), from a start on which the byte is
  known to be 0 (`startWT`), and at the frame's end the byte known to be 0 (`finIT`). The byte is not in the walk's guard: a store whose target the walk does not
  know forgets it, and then the end fails. A store of the routine byte by its address cuts a path (`FrameKeep.ctlI`), so the path that sets the byte does not
  come to its store.

So (`frame_tc`): a frame with the hypotheses of `AreaInv.frame_inv` that starts with the byte 0 ends with it 0; a frame in control that does not come to the
player's routine keeps it (`keep_noCutT`). On the frames of `SurfaceFrames.OnFrames` (`OnFrames.tcAll`): if the machine at control has it 0, every counted
frame before the touch ends with it 0, and so does every frame not counted between them (`OnFrames.tcLag`); so every frame up to the touch's frame, counted or
not, starts with it 0 (`OnFrames.tcFrames`). At control it is that of the box's machine (`SurfaceFrames.Start.tcB`, from the side pipe's rows), so with the
box's value 0 (a check on the ROM) the premise at control is a theorem (`OnFrames.tcRun`).

The searches are no part of the proof: the check walks every state of its tables. There is no game data in this file. Page: `1-1/e-2-10-3-30-TimerZero.md`.
-/

namespace Smbrta.TimerZero

open PipeTransition (frame)
open PipeTransitionAll (go)
open TaintRun
open PipeWrites
open PipeEntryRule (trace)
open LagFrames (preL opOf startL)
open AfterKeep (walkQ1)
open AreaCastle (CP)

variable {sy : Syms}

/-- the master timer control, as a RAM index -/
abbrev tcI (sy : Syms) : Nat := PhaseFrame.tcI sy

theorem tcI_lt : tcI sy < 2048 := PipeTransitionAll.mask_lt _

/-- the byte known to be 0 -/
def zeroAB : AB := ⟨0, 0xFF⟩

theorem zero_mem {x : UInt8} (h : x = 0) : zeroAB.mem x := by
  subst h
  show (0 : UInt8) &&& 0xFF = (0 : UInt8) &&& 0xFF
  rfl

/-! ## Walk 1: from the frame's start, the byte known 0 -/

/-- the starts of walk 1: those of `CtrlKeep`, with the byte known 0 -/
def startT (G : Guard) (pz : Nat) (x : Nat) (late b : Bool) : AS := (CtrlKeep.startP G pz late b).setK x zeroAB

/-- the search of walk 1's table, from the starts with the byte known 0 (as `CtrlKeep.searchR`); no part of the proof -/
partial def searchRT (G : Guard) (E : Env) (cut : UInt16) (pz : Nat) (pw : Bool) (x : Nat) : LagFrames.SL := Id.run do
  let ops := (aRows E).toArray
  let mut X : LagFrames.SL := [startT G pz x false false, startT G pz x false true, startT G pz x true false, startT G pz x true true].foldl
    (CtrlKeep.routeR G pz pw) {}
  while true do
    match X.pending.minEntry? with
    | none => break
    | some (key, A) =>
      X := { X with pending := X.pending.erase key }
      X := CtrlKeep.runR G E ops cut pz pw X A
  return X

/-- walk 1's table -/
def tableT (sy : Syms) (m0 : Machine) : CtrlKeep.Table :=
  let G := FrameKeep.guardK sy m0
  CtrlKeep.tableOfR G (CtrlKeep.pauseI sy m0) false
    (searchRT G (CtrlKeep.envR m0 (tcI sy)) sy.PlayerCtrlRoutine (CtrlKeep.pauseI sy m0) false (tcI sy))

/-- walk 1's configuration: the walk of `CtrlKeep` of the byte, with walk 1's table -/
def cfgT (sy : Syms) (m0 : Machine) : CtrlKeep.CfgR := CtrlKeep.cfgOf sy m0 (tableT sy m0) (tcI sy) false

/-- the check of walk 1, as `CtrlKeep.ctrlCheck1` with the starts `startT` -/
def ctrlCheckT (C : CtrlKeep.CfgR) (x : Nat) : Bool :=
  decide (C.G.late < dotsPerFrame) && C.cut != C.G.idle && C.t.all (CtrlKeep.walkR C fuelG) &&
    CtrlKeep.walkR C fuelG (startT C.G C.pz x false false) && CtrlKeep.walkR C fuelG (startT C.G C.pz x false true) &&
    CtrlKeep.walkR C fuelG (startT C.G C.pz x true false) && CtrlKeep.walkR C fuelG (startT C.G C.pz x true true)

section Walk1
variable {C : CtrlKeep.CfgR} {x : Nat}

/-- walk 1 starts: the state of the frame's start, with the byte followed, the low bit of the pause byte, and the byte `x` known 0 -/
theorem start_liveT (hO : ctrlCheckT C x = true) (hE : C.E.pad = AB.top) {m : Machine} {i : UInt8} (h0 : FrameStart C.G C.E m) (hx : m.ram.get! x = 0) :
    ∃ A, CtrlKeep.LiveR C (m.frame, m.ram.get! C.E.rkI) A (trace m i 0) := by
  simp only [ctrlCheckT, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h00⟩, h01⟩, h10⟩, h11⟩ := hO
  obtain ⟨b, hs⟩ := sim_startG hE h0
  have hs2 := LagFrames.sim_rk hs rfl
  have hs3 : Sim C.E (m.frame, m.ram.get! C.E.rkI) (startL C.G b) (trace m i 0) := { hs2 with pad := by rw [hE]; exact mem_top _ }
  have hs4 : Sim C.E (m.frame, m.ram.get! C.E.rkI) (CtrlKeep.startP C.G C.pz b (m.ram.get! C.pz &&& 1 != 0)) (trace m i 0) :=
    PipeEntryRule.sim_setK' hs3 (CtrlKeep.low_mem (m.ram.get! C.pz))
  have hs5 : Sim C.E (m.frame, m.ram.get! C.E.rkI) (startT C.G C.pz x b (m.ram.get! C.pz &&& 1 != 0)) (trace m i 0) :=
    PipeEntryRule.sim_setK' hs4 (zero_mem (by show (trace m i 0).ram.get! x = 0; exact hx))
  generalize (m.ram.get! C.pz &&& 1 != 0) = p at hs5
  refine ⟨_, hs5, ?_, fuelG, ?_⟩
  · show ((CtrlKeep.startP C.G C.pz b p).setK x zeroAB).k = 0
    rfl
  cases b <;> cases p
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **Walk 1, the whole frame** (as `CtrlKeep.cut_or_end2`, from a start with the byte `x` known 0): the frame comes to the cut, a first time, with the followed
byte as it began, or it ends with it as it began -/
theorem cut_or_endT (hO : ctrlCheckT C x = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray) (hE : C.E.pad = AB.top)
    {m : Machine} {i : UInt8} (h0 : FrameStart C.G C.E m) (hx : m.ram.get! x = 0) (hcl : ∀ n, FrameKeep.CleanK C.G C.q (trace m i n)) :
    (∃ k, (trace m i k).pc = C.cut ∧ (trace m i k).frame = m.frame ∧ (∀ j, j < k → (trace m i j).pc ≠ C.cut) ∧
      ∃ B, CtrlKeep.atCut C B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (trace m i k)) ∨
    ((∀ j, (trace m i j).frame = m.frame → (trace m i j).pc ≠ C.cut) ∧ ∃ B, CtrlKeep.endR C B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (frame m i)) := by
  have hO' := hO
  simp only [ctrlCheckT, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hO'
  obtain ⟨⟨⟨⟨⟨⟨_, hidle⟩, htab⟩, _⟩, _⟩, _⟩, _⟩ := hO'
  obtain ⟨A0, hl0⟩ := start_liveT hO hE h0 hx (i := i)
  have hp0 : (trace m i 0).pc ≠ C.cut := by
    show m.pc ≠ C.cut
    rw [h0.pc]
    exact fun h => hidle h.symm
  have key : ∀ j, (∃ A, CtrlKeep.LiveR C (m.frame, m.ram.get! C.E.rkI) A (trace m i j) ∧ (trace m i j).frame = m.frame ∧ m.fdot + 3 * j ≤ (trace m i j).fdot ∧
        ∀ j', j' ≤ j → (trace m i j').pc ≠ C.cut) ∨
      (∃ k, k ≤ j ∧ (trace m i k).pc = C.cut ∧ (trace m i k).frame = m.frame ∧ (∀ j', j' < k → (trace m i j').pc ≠ C.cut) ∧
        ∃ B, CtrlKeep.atCut C B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (trace m i k)) ∨
      ((trace m i j).frame = m.frame + 1 ∧ (∀ j', (trace m i j').frame = m.frame → (trace m i j').pc ≠ C.cut) ∧
        ∃ B, CtrlKeep.endR C B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (trace m i j)) := by
    intro j
    induction j with
    | zero =>
      refine Or.inl ⟨A0, hl0, rfl, ?_, fun j' hj' => ?_⟩
      · show m.fdot + 3 * 0 ≤ m.fdot
        omega
      · rw [show j' = 0 by omega]
        exact hp0
    | succ j ih =>
      rcases ih with ⟨A, h1, h2, h3, h4⟩ | ⟨k, hk1, hk2, hk3, hk4, hk6⟩ | ⟨h1, h1', B, h2, h3⟩
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true) := by simp [h2, hh]
        have e : trace m i (j + 1) = (go step (trace m i j)).2 := by
          show PipeEntryRule.nxt (m.frame + 1) (trace m i j) = _
          simp only [PipeEntryRule.nxt, if_neg hn]
        rcases CtrlKeep.live_stepR htab hkl hops h1 (hcl j) with ⟨A', a1, a2, a3, a4⟩ | ⟨a1, a2, _, B, b1, _, b3⟩ | ⟨a1, B, a2, a3⟩
        · rw [← e] at a1 a2 a3 a4
          refine Or.inl ⟨A', a1, a2.trans h2, by omega, fun j' hj' => ?_⟩
          by_cases h5 : j' ≤ j
          · exact h4 j' h5
          · rw [show j' = j + 1 by omega]
            exact a3
        · rw [← e] at a1 a2 b3
          exact Or.inr (Or.inl ⟨j + 1, Nat.le_refl _, a2, a1.trans h2, fun j' hj' => h4 j' (by omega), B, b1, b3⟩)
        · rw [← e] at a1 a3
          have hf1 : (trace m i (j + 1)).frame = m.frame + 1 := by rw [a1, h2]
          refine Or.inr (Or.inr ⟨hf1, fun j' hj' => ?_, B, a2, a3⟩)
          by_cases h5 : j' ≤ j
          · exact h4 j' h5
          · exfalso
            have hst : ((trace m i (j + 1)).frame ≥ m.frame + 1 || (trace m i (j + 1)).halted) = true := by simp [hf1]
            have e2 := PipeEntryRule.trace_stop hst (j' - (j + 1))
            rw [show j + 1 + (j' - (j + 1)) = j' by omega] at e2
            rw [e2, hf1] at hj'
            omega
      · exact Or.inr (Or.inl ⟨k, by omega, hk2, hk3, hk4, hk6⟩)
      · have hst : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by simp [h1]
        rw [PipeEntryRule.trace_stop hst 1]
        exact Or.inr (Or.inr ⟨h1, h1', B, h2, h3⟩)
  rcases key fuelPerFrame with ⟨A, h1, _, h3, _⟩ | ⟨k, _, hk2, hk3, hk4, hk6⟩ | ⟨_, h1', B, h2, h3⟩
  · exfalso
    have a1 := h1.1.hi
    have a2 := h1.1.lim
    have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
    omega
  · exact Or.inl ⟨k, hk2, hk3, hk4, hk6⟩
  · right
    rw [PipeEntryRule.frame_trace]
    exact ⟨h1', B, h2, h3⟩

end Walk1

/-! ## Walk 3: from the scroll handler's call, the byte known 0 -/

/-- walk 3's start: that of `AreaInv`, with the byte known 0 -/
def startWT (sy : Syms) (P : CP) (B : AS) : AS := (AreaInv.startW sy P B).setK (tcI sy) zeroAB

/-- what walk 3 asks at the frame's end: `AreaInv.finI`, and the byte known 0 -/
def finIT (sy : Syms) (P : CP) (B : AS) : Bool := AreaInv.finI P B && (B.getK (tcI sy)).isK && (B.getK (tcI sy)).v == 0

/-- the bytes that walk 3 takes over a store through an index or a pointer that it shows does not write them (`SideAcross.fixP`): those of `AreaCastle.fbOf`, and the
master timer control -/
def fbT (sy : Syms) (P : CP) : List Nat := AreaCastle.fbOf P ++ [tcI sy]

/-- walk 3's search (as `AreaInv.searchW`), with the byte among the bytes that the search does not forget; no part of the proof -/
def searchWT (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : PrevKeep.PS :=
  let S := FrameKeep.spotOf sy m0
  let G := AreaInv.guardI sy m0 P
  let E := PipeEntryRule.envOf m0
  let key := AreaCastle.keyC sy P S G
  let kp := fbT sy P
  let X := starts.foldl (SideRange.routeB S G kp key) {}
  (SideAcross.searchI S G E key (aRows E).toArray (AreaInv.spI sy m0 P E) (AreaCastle.okC sy) (FrameKeep.ctlI sy) kp kp []
    SideRange.wLim 1000000000 { P := { X } }).1.P

/-- walk 3's table (as `AreaInv.cfgW`, from `searchWT`) -/
def cfgWT (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := AreaInv.guardI sy m0 P
  let E := PipeEntryRule.envOf m0
  let key := AreaCastle.keyC sy P S G
  let q := FrameKeep.tableOfKW key (searchWT sy m0 P starts).X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := AreaInv.spI sy m0 P E, ok := AreaCastle.okC sy }

/-- what the first walk asks at the scroll handler's call: walk 3 succeeds -/
def atWT (sy : Syms) (P : CP) (C : SideRange.CfgR) (B : AS) : Bool :=
  AreaCastle.walkC C (fbT sy P) (FrameKeep.ctlI sy) (finIT sy P) FrameKeep.fuelK (startWT sy P B)

/-- the walk of the pause bit up to the cut, then the first walk to the scroll handler's call, then walk 3 -/
def cfgPWT (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) (P : CP) (C : SideRange.CfgR) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atWT sy P C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check of walk 3**, as `AreaInv.checkW` with the byte known 0 -/
def checkWT (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P1
  let C := cfgWT sy m0 P (P1.stops.toList.map (startWT sy P))
  (AreaCastle.fbOf P).all (fun i => decide (i < 2048)) && (AreaInv.bytes P).all (fun i => decide (i < 2048)) &&
    CtrlKeep.ctrlCheck1 (cfgPWT sy m0 v q C1 P C) &&
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atWT sy P C) FrameKeep.fuelK) &&
    AreaCastle.tableOKC C (fbT sy P) (FrameKeep.ctlI sy) (finIT sy P) FrameKeep.fuelK

/-- **The check of walk 2**: the walk of `PlaceKeep` of the byte from the player's routine to the scroll handler's call -/
def checkP (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  sy.PlayerCtrlRoutine != sy.PlayerSubs && CtrlKeep.ctrlCheck1 (PlaceKeep.cfgPb sy m0 v q (PlaceKeep.pbCfg sy m0 v (tcI sy) cuts)) &&
    (PlaceKeep.pbCfg sy m0 v (tcI sy) cuts).t.all (PlaceKeep.walkQP (PlaceKeep.pbCfg sy m0 v (tcI sy) cuts) (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK)

/-- **The checks on the ROM of this file** -/
def check (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  ctrlCheckT (cfgT sy m0) (tcI sy) && checkP sy m0 v && checkWT sy m0 v P

/-! ## One frame -/

section Frame
variable {m0 : Machine}

/-- **The byte at the player's routine** is that of the frame's start, on a frame that starts with it 0 (walk 1) -/
theorem keep_cutT (hc : ctrlCheckT (cfgT sy m0) (tcI sy) = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (htc : m.ram.get! (tcI sy) = 0)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) {k : Nat}
    (hk : (trace m i k).pc = sy.PlayerCtrlRoutine) (hf : (trace m i k).frame = m.frame)
    (hfirst : ∀ j, j < k → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) : (trace m i k).ram.get! (tcI sy) = 0 := by
  rcases cut_or_endT (C := cfgT sy m0) hc rfl rfl rfl (CtrlKeep.cfg_start _ _ false h0) htc hcl with ⟨k₀, a1, a2, a3, B, hB, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = k := by
      rcases Nat.lt_trichotomy k₀ k with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd hk (a3 k h)
    subst hk0
    simp only [CtrlKeep.atCut, Bool.and_eq_true, Bool.not_eq_true'] at hB
    have h1 := hs.rkv hB.1.1.1.1.1.1
    rw [if_neg (by simp [hB.1.1.1.1.1.2])] at h1
    have h2 : (trace m i k₀).ram.get! (tcI sy) = m.ram.get! (tcI sy) := h1
    rw [h2]
    exact htc
  · exact absurd hk (hno k hf)

/-- **A frame in control that does not come to the player's routine keeps the byte 0** (walk 1 to the frame's end) -/
theorem keep_noCutT (hc : ctrlCheckT (cfgT sy m0) (tcI sy) = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (htc : m.ram.get! (tcI sy) = 0)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hn : ∀ k, (trace m i k).frame = m.frame → (trace m i k).pc ≠ sy.PlayerCtrlRoutine) : (frame m i).ram.get! (tcI sy) = 0 := by
  rcases cut_or_endT (C := cfgT sy m0) hc rfl rfl rfl (CtrlKeep.cfg_start _ _ false h0) htc hcl with ⟨k, h1, h2, _, _⟩ | ⟨_, B, hB, hs⟩
  · exact absurd h1 (hn k h2)
  · simp only [CtrlKeep.endR, Bool.and_eq_true, Bool.not_eq_true'] at hB
    have h1 := hs.rkv hB.1.1
    rw [if_neg (by simp [hB.1.2])] at h1
    have h2 : (frame m i).ram.get! (tcI sy) = m.ram.get! (tcI sy) := h1
    rw [h2]
    exact htc

/-- **The byte at the scroll handler's call** is that at the player's routine (walk 2, as `AreaInv.keep_subsI` for the offsets) -/
theorem keep_subsT (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hp : checkP sy m0 v = true) {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    (trace m i k).ram.get! (tcI sy) = (trace m i n₀).ram.get! (tcI sy) := by
  simp only [checkP, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
  generalize CtrlKeep.cutTable sy m0 true = q at hp
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp
  obtain ⟨⟨hne1, h1⟩, ht⟩ := hp
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have hV := EdgeStep.watched_at hc h0 hclK hv harr hf0 hfirst
  exact AreaInv.subs_gen (C1 := PlaceKeep.pbCfg sy m0 v (tcI sy) cuts) hc rfl rfl rfl rfl rfl h1 ht hne1 h0 hcl hx harr hf0 hfirst hV hk hpc hb

/-- **One frame in control that comes to the player's routine and starts with the master timer control 0 ends with it 0.** The hypotheses are those of
`AreaInv.frame_inv`: the frame starts in the idle loop in control with `AreaInv.Inv`, the jumpspring's byte 0 and `SideAcross.FactsAt`; its instructions meet
`CleanK` of `FrameKeep.guardE`, write neither the routine, nor the mode, nor the task by its address, and meet `StairIn`; from the scroll handler's call on they
meet `MissA`. `hr`, `ha`, `hT` are the checks on the ROM. -/
theorem frame_tc {v : UInt8} {P : CP} (hT : check sy m0 v P = true) (hr : AreaInv.check sy m0 v P = true) (ha : SideAcross.check sy m0 v = true)
    {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) (hsp : peek m sy.JumpspringAnimCtrl = 0) (hI : AreaInv.Inv P m) (htc : m.ram.get! (tcI sy) = 0) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hA : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → AreaInv.MissA P (trace m i n))
    (hS : ∀ n, (trace m i n).frame = m.frame → AreaInv.StairIn sy m0 (trace m i n)) :
    (frame m i).ram.get! (tcI sy) = 0 := by
  simp only [check, Bool.and_eq_true] at hT
  obtain ⟨⟨hT1, hT2⟩, hW⟩ := hT
  obtain ⟨_, hFc⟩ := AreaInv.check_parts hr
  obtain ⟨_, hka⟩ := SideAcross.check_parts ha
  simp only [checkWT, Bool.and_eq_true] at hW
  obtain ⟨⟨⟨⟨hl, hlb⟩, hp1⟩, hp2⟩, hp3⟩ := hW
  have hfb := AreaCastle.fb_lt hl
  have hbl : ∀ d ∈ AreaInv.bytes P, d < 2048 := by
    intro d hd
    have := List.all_eq_true.1 hlb d hd
    simpa using this
  have hob : ∀ d ∈ AreaInv.offs P, d < 2048 := fun d hd => hbl d (List.mem_append_right _ hd)
  have hcc : P.aol + 2 < 2048 := hfb _ (by simp [AreaCastle.fbOf])
  have hfbT : ∀ d ∈ fbT sy P, d < 2048 := by
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact hfb d h
    · rw [List.mem_singleton.1 h]
      exact tcI_lt
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp3
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp3
  generalize AfterKeep.q1Search sy m0 v cuts = P1 at hp1 hp2 hp3
  rcases CtrlKeep.cut_or_end2 (C := cfgPWT sy m0 v q (AfterKeep.q1Cfg sy m0 v P1) P (cfgWT sy m0 P (P1.stops.toList.map (startWT sy P))))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P1) (FrameKeep.ctlI sy) sy.PlayerSubs (atWT sy P (cfgWT sy m0 P (P1.stops.toList.map (startWT sy P))))
        FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P1) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    -- the six bytes of `AreaInv.Inv` and the master timer control at the scroll handler's call
    have hspn : peek (trace m i k₀) sy.JumpspringAnimCtrl = 0 :=
      ((CtrlKeep.ctrl_keep hc h0 hclK a1 a2 a4).keep sy.JumpspringAnimCtrl (by simp [CtrlKeep.keepA])).trans hsp
    have e1 := AreaInv.keep_cutI hFc h0 hclK a1 a2 a4
    have e2 := AreaInv.keep_subsI hc hFc h0 hclF hx hv a1 a2 a4 hspn (Nat.le_of_lt hkq) hqq hbq
    have hIq : AreaInv.Inv P (trace m i kq) := AreaInv.inv_of_eq hI (fun d hd => (e2 d hd).trans (e1 d hd))
    have t1 := keep_cutT hT1 h0 htc hclK a1 a2 a4
    have t2 := keep_subsT hc hT2 h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have htq : (trace m i kq).ram.get! (tcI sy) = 0 := t2.trans t1
    -- the two bytes of `SideAcross.InvB` there
    have f1 := SideAcross.keep_cutA hka h0 hclK a1 a2 a4
    have f2 := SideAcross.keep_subsA hc hka h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have hIB : SideAcross.InvB sy (trace m i kq) := by
      unfold SideAcross.InvB
      rw [f2 (SideAcross.bcpI sy) (by simp), f2 (SideAcross.sdoI sy) (by simp), f1 (SideAcross.bcpI sy) (by simp), f1 (SideAcross.sdoI sy) (by simp)]
      exact hF.1
    have hsS := PipeEntryRule.sim_setK' (AreaInv.sim_setI (P := P) (SideAcross.sim_setB hsq hIB) hIq) (zero_mem htq) (d := tcI sy)
    have hw1 : AreaCastle.walkC (cfgWT sy m0 P (P1.stops.toList.map (startWT sy P))) (fbT sy P) (FrameKeep.ctlI sy) (finIT sy P) FrameKeep.fuelK
        (startWT sy P Bq) = true := hatq
    obtain ⟨_, Bf, hfin, hsf⟩ := AreaCastle.okC_all (C := cfgWT sy m0 P (P1.stops.toList.map (startWT sy P)))
      (H := fun m => AreaInv.MissA P m ∧ AreaInv.StairIn sy m0 m)
      hfbT (AreaInv.cov_spI (m0 := m0) hob hcc) hp3 rfl rfl hw1 hsS hfq hdq
      (fun j hj hfj => AreaInv.cleanK_I (hcl j) (hF.2 j hfj) (hA kq j (Nat.le_of_lt hkq) hj hqq hfj))
      (fun j hj hfj => ⟨hA kq j (Nat.le_of_lt hkq) hj hqq hfj, hS j hfj⟩) hx'
    simp only [finIT, Bool.and_eq_true, beq_iff_eq] at hfin
    obtain ⟨⟨_, hk1⟩, hv1⟩ := hfin
    rw [PipeEntryRule.known_eq hk1 (hsf.ram _ tcI_lt)]
    exact hv1
  · exact absurd harr (hno n₀ hf0)

end Frame

end Smbrta.TimerZero

/-! ## On the frames of `SurfaceFrames.OnFrames` -/

namespace Smbrta.SurfaceFrames

open PoleJoin (Box)

variable {sy : Syms} {m0 : Machine} {B : Box} {T J g : Nat} {seq : Nat → Machine} {Sr : FrameKeep.RealRun} {ar : Nat} {K : FrameKeep.Frames sy m0 Sr ar g seq}

/-- **The frames not counted before the counted frame `j` keep the master timer control 0**: each starts in control and does not come to the player's routine
(`OnFrames.lagNo`), and walk 1 shows that such a frame keeps it 0 (`TimerZero.keep_noCutT`) -/
theorem OnFrames.tcLag (hck : CtrlKeep.ctrlCheck sy m0 = true) (hT : TimerZero.ctrlCheckT (TimerZero.cfgT sy m0) (TimerZero.tcI sy) = true)
    (O : OnFrames sy m0 B T J g seq K) (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n))
    {v : UInt8} (Ar : AreaRun sy m0 K v) {j : Nat} (h1 : 1 ≤ j) (h3 : j ≤ g) (h0 : (seq (j - 1)).ram.get! (TimerZero.tcI sy) = 0) :
    (K.fm j).ram.get! (TimerZero.tcI sy) = 0 := by
  have ho := K.order (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at ho
  have hg := K.ix_mono j g (by omega) (Nat.le_refl g)
  have h0' : (K.all (K.ix (j - 1))).ram.get! (TimerZero.tcI sy) = 0 := by
    rw [K.at_ix (j - 1) (by omega)] at h0
    exact h0
  have step : ∀ d, K.ix (j - 1) + d + 1 ≤ K.ix j → (K.all (K.ix (j - 1) + d)).ram.get! (TimerZero.tcI sy) = 0 := by
    intro d
    induction d with
    | zero => exact fun _ => h0'
    | succ d ih =>
      intro hd
      have hn := K.next (K.ix (j - 1) + d)
      rw [show K.ix (j - 1) + (d + 1) = K.ix (j - 1) + d + 1 by omega, hn]
      exact TimerZero.keep_noCutT hT (hst _ (by omega)) (ih (by omega)) (K.clean _ (by omega))
        (O.lagNo hck Ar hst j h1 h3 _ (by omega) (by omega))
  have e := step (K.ix j - 1 - K.ix (j - 1)) (by omega)
  rw [show K.ix (j - 1) + (K.ix j - 1 - K.ix (j - 1)) = K.ix j - 1 by omega] at e
  exact e

/-- **`TimerZero.frame_tc` on the counted frame `j` before the touch**: from the master timer control 0 and `AreaInv.Inv` at its start, the frame ends with the
master timer control 0. The hypotheses of `AreaInv.frame_inv` come as in `OnFrames.frameInv` -/
theorem OnFrames.frameTC (hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hT : TimerZero.check sy m0 v (AreaCastle.placesOf sy m0) = true)
    (O : OnFrames sy m0 B T J g seq K) (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n))
    (Ar : AreaRun sy m0 K v) {j : Nat} (h1 : 1 ≤ j) (h3 : j < g) (hI : AreaInv.Inv (AreaCastle.placesOf sy m0) (K.fm j))
    (htc : (K.fm j).ram.get! (TimerZero.tcI sy) = 0) : (seq j).ram.get! (TimerZero.tcI sy) = 0 := by
  have a2 := K.ix_mono j g (by omega) (Nat.le_refl g)
  have a3 := K.order j h3
  have a5 := K.ix_mono 0 j (by omega) (by omega)
  have harr := O.arrive hck hst h1 (by omega)
  have hAf : CtrlKeep.AreaOK sy v (O.fm j) := Ar.all _ (by omega)
  have h0 := start_fm hst h1 (by omega)
  have hclE := K.cleanE (K.ix j - 1) (by show K.ix j - 1 < K.ix g; omega)
  have hxs := K.noStore (K.ix j - 1) (by show K.ix j - 1 + 1 < K.ix g; omega)
  have hF : SideAcross.FactsAt sy (K.fm j) (K.pad j) := Ar.facts (K.ix j - 1) (by omega)
  have hsp : peek (K.fm j) sy.JumpspringAnimCtrl = 0 :=
    (O.lagKeep hck hst Ar h1 (by omega) _ (keepA_mem (by simp))).trans (O.state j h1 (by omega)).spring
  have h := TimerZero.frame_tc hT Ar.ai Ar.ac h0 hclE hxs hck hAf hF hsp hI htc harr.1 harr.2.1 harr.2.2
    (O.areaW j h1 h3) (fun n _ => Ar.stair (K.ix j - 1) (by omega) n)
  rw [K.ends j h1 (by omega)]
  exact h

/-- **The master timer control is 0 at the end of every counted frame before the touch**, when it is 0 at control (`h0`): by `OnFrames.frameTC` and the frames
not counted between (`OnFrames.tcLag`), with `AreaInv.Inv` at each start (`OnFrames.invAll`, `OnFrames.invLag`). So every counted frame before the touch
also starts with it 0 (`OnFrames.tcLag`). `hT` is the check on the ROM. -/
theorem OnFrames.tcAll (hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hT : TimerZero.check sy m0 v (AreaCastle.placesOf sy m0) = true)
    (O : OnFrames sy m0 B T J g seq K) (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n))
    (Ar : AreaRun sy m0 K v) (h0 : (seq 0).ram.get! (TimerZero.tcI sy) = 0) : ∀ j, j < g → (seq j).ram.get! (TimerZero.tcI sy) = 0 := by
  have hT1 : TimerZero.ctrlCheckT (TimerZero.cfgT sy m0) (TimerZero.tcI sy) = true := by
    simp only [TimerZero.check, Bool.and_eq_true] at hT
    exact hT.1.1
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro h3
    have hl := O.tcLag hck hT1 hst Ar (j := j + 1) (by omega) (by omega) (ih (by omega))
    have hI : AreaInv.Inv (AreaCastle.placesOf sy m0) (K.fm (j + 1)) :=
      AreaInv.inv_of_eq (O.invAll hck hst Ar j (by omega)) (O.invLag hck hst Ar (j := j + 1) (by omega) (by omega))
    exact O.frameTC hck hT hst Ar (j := j + 1) (by omega) h3 hI hl

/-- **Every counted frame before the touch starts with the master timer control 0**, when it is 0 at control -/
theorem OnFrames.tcStart (hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hT : TimerZero.check sy m0 v (AreaCastle.placesOf sy m0) = true)
    (O : OnFrames sy m0 B T J g seq K) (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n))
    (Ar : AreaRun sy m0 K v) (h0 : (seq 0).ram.get! (TimerZero.tcI sy) = 0) {j : Nat} (h1 : 1 ≤ j) (h3 : j ≤ g) :
    (K.fm j).ram.get! (TimerZero.tcI sy) = 0 := by
  have hT1 : TimerZero.ctrlCheckT (TimerZero.cfgT sy m0) (TimerZero.tcI sy) = true := by
    simp only [TimerZero.check, Bool.and_eq_true] at hT
    exact hT.1.1
  exact O.tcLag hck hT1 hst Ar h1 h3 (O.tcAll hck hT hst Ar h0 (j - 1) (by omega))

/-- **Every frame of the run before the touch, counted or not, starts with the master timer control 0**, when it is 0 at control: the counted frames' ends by
`OnFrames.tcAll`, and the frames not counted between by walk 1 (`TimerZero.keep_noCutT`) -/
theorem OnFrames.tcFrames (hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hT : TimerZero.check sy m0 v (AreaCastle.placesOf sy m0) = true)
    (O : OnFrames sy m0 B T J g seq K) (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n))
    (Ar : AreaRun sy m0 K v) (h0 : (seq 0).ram.get! (TimerZero.tcI sy) = 0) : ∀ n, n < K.ix g → (K.all n).ram.get! (TimerZero.tcI sy) = 0 := by
  have hT1 : TimerZero.ctrlCheckT (TimerZero.cfgT sy m0) (TimerZero.tcI sy) = true := by
    simp only [TimerZero.check, Bool.and_eq_true] at hT
    exact hT.1.1
  have hA := O.tcAll hck hT hst Ar h0
  have hin : ∀ j, 1 ≤ j → j ≤ g → ∀ d, K.ix (j - 1) + d + 1 ≤ K.ix j → (K.all (K.ix (j - 1) + d)).ram.get! (TimerZero.tcI sy) = 0 := by
    intro j h1 h3 d
    have ho := K.order (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at ho
    have hg := K.ix_mono j g (by omega) (Nat.le_refl g)
    have h0' : (K.all (K.ix (j - 1))).ram.get! (TimerZero.tcI sy) = 0 := by
      have e := hA (j - 1) (by omega)
      rw [K.at_ix (j - 1) (by omega)] at e
      exact e
    induction d with
    | zero => exact fun _ => h0'
    | succ d ih =>
      intro hd
      have hn := K.next (K.ix (j - 1) + d)
      rw [show K.ix (j - 1) + (d + 1) = K.ix (j - 1) + d + 1 by omega, hn]
      exact TimerZero.keep_noCutT hT1 (hst _ (by omega)) (ih (by omega)) (K.clean _ (by omega))
        (O.lagNo hck Ar hst j h1 h3 _ (by omega) (by omega))
  have P : ∀ j, j ≤ g → ∀ n, n ≤ K.ix j → n < K.ix g → (K.all n).ram.get! (TimerZero.tcI sy) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ n hn _
      have hn0 : n = 0 := by rw [K.ix0] at hn; omega
      have e0 : seq 0 = K.all 0 := by rw [K.at_ix 0 (Nat.zero_le _), K.ix0]
      rw [hn0, ← e0]
      exact h0
    | succ j ih =>
      intro hj n hn hng
      by_cases h1 : n ≤ K.ix j
      · exact ih (by omega) n h1 hng
      · by_cases h2 : n = K.ix (j + 1)
        · rcases Nat.lt_or_ge (j + 1) g with hlt | hge
          · have e := hA (j + 1) hlt
            rw [K.at_ix (j + 1) (by omega)] at e
            rw [h2]
            exact e
          · have e : j + 1 = g := by omega
            rw [e] at h2
            omega
        · have e := hin (j + 1) (by omega) hj (n - K.ix j) (by simp only [Nat.add_sub_cancel]; omega)
          simp only [Nat.add_sub_cancel] at e
          rw [show K.ix j + (n - K.ix j) = n by omega] at e
          exact e
  exact fun n hn => P g (Nat.le_refl g) n (Nat.le_of_lt hn) hn

/-- **The master timer control at control** is that of the box's machine `B.m` (`Start.tcB`, round 41: the rows of the side pipe's change know it at each state
with control) -/
theorem tc_of_start {m : Machine} (st : Start sy B m) (hB : peek B.m sy.TimerControl = 0) : m.ram.get! (TimerZero.tcI sy) = 0 := by
  have e := st.tcB sy.TimerControl (by simp [tcBytes])
  show peek m sy.TimerControl = 0
  rw [e]
  exact hB

/-- **Every frame of the run before the touch, counted or not, starts with the master timer control 0**: `OnFrames.tcFrames` with the master timer control at
control from `Start` (`tc_of_start`) and the box's machine (`hB`, a check on the ROM) -/
theorem OnFrames.tcRun (hck : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hT : TimerZero.check sy m0 v (AreaCastle.placesOf sy m0) = true)
    (O : OnFrames sy m0 B T J g seq K) (hst : ∀ n, n < K.ix g → FrameKeep.StartK sy m0 (K.all n))
    (Ar : AreaRun sy m0 K v) (st : Start sy B (seq 0)) (hB : peek B.m sy.TimerControl = 0) :
    ∀ n, n < K.ix g → (K.all n).ram.get! (TimerZero.tcI sy) = 0 :=
  O.tcFrames hck hT hst Ar (tc_of_start st hB)

end Smbrta.SurfaceFrames
