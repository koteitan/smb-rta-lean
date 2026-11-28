import Theorems.TimerZero

/-!
# Above ground: the side collision's timer stays at most the push's value, and a frame that ends with that value ends with the speed 0

The side collision's timer `s` (`ScrollRule.places.sideB`) is written by its address only in the push (`ImpedePlayerMove`), which stores the push's value
`t = PushTimer.pushT` there and 0 to his speed `v` on the same path. The timers' routine of the NMI decrements it, when it is not 0 and the master timer control
is 0. Here three walks of TaintRun's abstract machine show, for one frame in control that starts with the master timer control 0 and `s ≤ t`:

* walk 1, from the frame's start to the first arrival at the player's routine (the cut of `CtrlKeep`): there `s < t`. For `1 ≤ s < t` this is
  `SideTimer.side_at` (`s` or `s − 1` there). For `s = 0` and for `s = t` the walk of `CtrlKeep` that follows the master timer control starts from states on
  which both bytes are known (`startS`, `ksOf`); with them known, the timers' routine takes one branch, and the walk asks at the cut that `s` is known to be
  `decT s` (0, or `t − 1`): `cfgS`, `side_cutS`.
* walk 2, from the player's routine to the scroll handler's call: `PlaceKeep.keep_place` keeps `s`.
* walk 3, from the scroll handler's call to the frame's end: the walk of `PushTimer` (`PushTimer.walkKS`, its guard `PushTimer.guardS` protects `s` and his
  speed) with `s` followed, from the scroll handler's call (`sbCfg`). At the frame's end it asks that `s` is still followed, or that `s` is known to be `t` and
  his speed known to be 0 (`finSB`). The conditions on each instruction are those of `PushTimer.pix_end`: `PositionKeep.PosW` (the field `posW`) and
  `PushTimer.SideW` at the stores that may reach the timer (`OnFrames.sideWAt`). `side_end`.

So (`frame_side`): such a frame ends with `s ≤ t`, and if it ends with `s = t` it ends with `v = 0`. A frame that does not come to the player's routine keeps
`s` (`SideTimer.side_noCut`).

And (`v0_step`): from the speed 0 one frame of `hstep` leaves the speed at most 16, by the potential of `Potential` (`Potential.Facts`) and a check on the
ROM of three numbers (`v0Check`): 255 + 2·c + g_fast < 17·256. So a frame from the speed 0 moves him by at most 16·16 = 256 (1 px) up to the scroll handler.

The searches are no part of the proof: the checks walk every state of their tables. No game data. Page: `1-1/e-2-10-3-31-SideBound.md`.
-/

namespace Smbrta.SideBound

open PipeTransition (frame)
open PipeTransitionAll (go)
open TaintRun
open PipeWrites
open PipeEntryRule (trace)
open LagFrames (preL opOf startL)
open AfterKeep (walkQ1 rkOn)

variable {sy : Syms}

/-- the side collision's timer, as an index of RAM: the operand of the scroll handler's load of it -/
abbrev sI (sy : Syms) (m0 : Machine) : Nat := (ScrollRule.places sy m0).sideB

/-- his speed, as an index of RAM -/
abbrev vI (sy : Syms) : Nat := (sy.Player_X_Speed &&& 0x7FF).toNat

/-- the timer after the timers' routine of one frame: one less, or 0 -/
def decT (t : UInt8) : UInt8 := if t == 0 then 0 else t - 1

/-! ## Walk 1: from the frame's start, the timer and the master timer control known -/

/-- the starts of walk 1: those of `CtrlKeep`, with the bytes of `ks` known -/
def startS (G : Guard) (pz : Nat) (ks : List (Nat × AB)) (late b : Bool) : AS :=
  ks.foldl (fun A p => A.setK p.1 p.2) (CtrlKeep.startP G pz late b)

/-- the master timer control known 0 and the timer known `t` -/
def ksOf (sy : Syms) (m0 : Machine) (t : UInt8) : List (Nat × AB) := [(TimerZero.tcI sy, AB.known 0), (sI sy m0, AB.known t)]

/-- the search of walk 1's table, from the starts `startS` (as `CtrlKeep.searchR`); no part of the proof -/
partial def searchRS (G : Guard) (E : Env) (cut : UInt16) (pz : Nat) (pw : Bool) (ks : List (Nat × AB)) : LagFrames.SL := Id.run do
  let ops := (aRows E).toArray
  let mut X : LagFrames.SL := [startS G pz ks false false, startS G pz ks false true, startS G pz ks true false, startS G pz ks true true].foldl
    (CtrlKeep.routeR G pz pw) {}
  while true do
    match X.pending.minEntry? with
    | none => break
    | some (key, A) =>
      X := { X with pending := X.pending.erase key }
      X := CtrlKeep.runR G E ops cut pz pw X A
  return X

/-- walk 1's table, for the timer `t` at the frame's start: states with other values of the pause byte are not joined (as `SideTimer.sideTable`), so that a
frame that skips the timers as paused does not join one that does not -/
def tableS (sy : Syms) (m0 : Machine) (t : UInt8) : CtrlKeep.Table :=
  let G := FrameKeep.guardK sy m0
  CtrlKeep.tableOfR G (CtrlKeep.pauseI sy m0) true
    (searchRS G (CtrlKeep.envR m0 (TimerZero.tcI sy)) sy.PlayerCtrlRoutine (CtrlKeep.pauseI sy m0) true (ksOf sy m0 t))

/-- walk 1's configuration: the walk of `CtrlKeep` of the master timer control, with walk 1's table, and at the cut the timer known `decT t` -/
def cfgS (sy : Syms) (m0 : Machine) (t : UInt8) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgOf sy m0 (tableS sy m0 t) (TimerZero.tcI sy) true with after := fun B => knownIs B (sI sy m0, decT t) }

/-- the check of walk 1, as `CtrlKeep.ctrlCheck1` with the starts `startS` -/
def ctrlCheckS (C : CtrlKeep.CfgR) (ks : List (Nat × AB)) : Bool :=
  decide (C.G.late < dotsPerFrame) && C.cut != C.G.idle && C.t.all (CtrlKeep.walkR C fuelG) &&
    CtrlKeep.walkR C fuelG (startS C.G C.pz ks false false) && CtrlKeep.walkR C fuelG (startS C.G C.pz ks false true) &&
    CtrlKeep.walkR C fuelG (startS C.G C.pz ks true false) && CtrlKeep.walkR C fuelG (startS C.G C.pz ks true true)

/-- **The checks of walk 1**: for the timer 0 and for the push's value -/
def check1 (sy : Syms) (m0 : Machine) : Bool :=
  ctrlCheckS (cfgS sy m0 0) (ksOf sy m0 0) && ctrlCheckS (cfgS sy m0 (PushTimer.pushT sy m0)) (ksOf sy m0 (PushTimer.pushT sy m0))

/-! ## Walk 3: from the scroll handler's call to the frame's end, the timer followed -/

/-- **What walk 3 asks at the frame's end**: the timer still followed, or the timer known to be the push's value and his speed known to be 0 -/
def finSB (sy : Syms) (m0 : Machine) (B : AS) : Bool :=
  (B.rk && !B.spent) || (PushTimer.eqAt (sI sy m0) (PushTimer.pushT sy m0) B && PushTimer.eqAt (vI sy) 0 B)

/-- walk 3's search, from the states at the scroll handler's call `starts`, with the timer followed: no part of the proof -/
def searchSB (sy : Syms) (m0 : Machine) (starts : List AS) : PrevKeep.PS :=
  let S := FrameKeep.spotOf sy m0
  let G := PushTimer.guardS sy m0
  let E := { PipeEntryRule.envOf m0 with rkI := sI sy m0 }
  let key := PrevKeep.keyP S G []
  let X := (starts.map rkOn).foldl (PrevKeep.routeP S G [] key) {}
  PushTimer.searchS S G E key (aRows E).toArray (CollideKeep.rkOff E) (finSB sy m0) (FrameKeep.ctlI sy) (EdgeStep.cutPos sy m0)
    (PushTimer.okS sy m0 E) (PushTimer.sideP sy m0) sy.PlayerSubs { X }

/-- **Walk 3's table**, from the states at the scroll handler's call `starts` -/
def sbCfg (sy : Syms) (m0 : Machine) (starts : List AS) : FrameKeep.CfgK :=
  let S := FrameKeep.spotOf sy m0
  let G := PushTimer.guardS sy m0
  let E := { PipeEntryRule.envOf m0 with rkI := sI sy m0 }
  let key := PrevKeep.keyP S G []
  let q := FrameKeep.tableOfKW key (searchSB sy m0 starts).X
  { E, ops := (aRows E).toArray, S, G, W := [], t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, fin := finSB sy m0 }

/-- walk 3 from a state at the scroll handler's call -/
def walkSB (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) : Nat → AS → Bool :=
  PushTimer.walkKS C (CollideKeep.rkOff C.E) (FrameKeep.ctlI sy) (EdgeStep.cutPos sy m0) (PushTimer.okS sy m0 C.E) (PushTimer.sideP sy m0) sy.PlayerSubs

/-- what the first walk asks at the scroll handler's call: walk 3 succeeds, with the timer followed -/
def atSB (sy : Syms) (m0 : Machine) (C : FrameKeep.CfgK) (B : AS) : Bool := walkSB sy m0 C FrameKeep.fuelK (rkOn B)

/-- the walk of the pause bit up to the cut, then the first walk of `AfterKeep` to the scroll handler's call, then walk 3 -/
def cfgPSB (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 C : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atSB sy m0 C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check of walk 3**: the walk of the pause bit up to the cut; from there the first walk of `AfterKeep` to the scroll handler's call; from there walk 3 -/
def check3 (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P
  let C := sbCfg sy m0 P.stops.toList
  decide (256 ≤ sI sy m0) && sy.PlayerSubs != sy.EndlessLoop && sy.PlayerCtrlRoutine != sy.PlayerSubs &&
    CtrlKeep.ctrlCheck1 (cfgPSB sy m0 v q C1 C) && C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atSB sy m0 C) FrameKeep.fuelK) &&
    C.t.all (walkSB sy m0 C FrameKeep.fuelK)

/-- the search's failures of walk 3, for a program (no part of the proof) -/
def fails3 (sy : Syms) (m0 : Machine) (v : UInt8) : Nat × Nat × List Nat :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P := AfterKeep.q1Search sy m0 v cuts
  let R := searchSB sy m0 P.stops.toList
  (R.X.done.size, R.X.fails, R.X.failPcs.toList.map (·.1))

/-! ## From the speed 0: one frame of `hstep` -/

/-- **The check on the ROM of the speed after a frame from the speed 0**: the charge `c` of `Potential` twice, the largest friction adder and a subspeed below
256 are below 17·256 -/
def v0Check (sy : Syms) (m0 : Machine) : Bool := decide (255 + 2 * Potential.c sy m0 + Potential.gFast sy m0 < 17 * 256)

/-- **All the checks of this file** -/
def check (sy : Syms) (m0 : Machine) (v : UInt8) : Bool := check1 sy m0 && check3 sy m0 v && v0Check sy m0

theorem check_parts {m0 : Machine} {v : UInt8} (h : check sy m0 v = true) : (check1 sy m0 = true ∧ check3 sy m0 v = true) ∧ v0Check sy m0 = true := by
  simp only [check, Bool.and_eq_true] at h
  exact h

/-- the places of the scroll handler depend only on the program -/
theorem places_congr {m m' : Machine} (hp : m.prg = m'.prg) (hk : m.prgMask = m'.prgMask) : ScrollRule.places sy m = ScrollRule.places sy m' := by
  unfold ScrollRule.places
  simp only [FrameModel.Rom.of, hp, hk, SurfaceRead.findOp_congr hp hk, SurfaceRead.places_congr hp hk]

/-! ## Walk 1 on the machine -/

section Walk1
variable {C : CtrlKeep.CfgR}

theorem sim_foldK {E : Env} {F : Nat × UInt8} : ∀ (ks : List (Nat × AB)) {A : AS} {m : Machine}, Sim E F A m → (∀ p ∈ ks, p.2.mem (m.ram.get! p.1)) →
    Sim E F (ks.foldl (fun A p => A.setK p.1 p.2) A) m
  | [], _, _, hs, _ => hs
  | p :: t, _, _, hs, hk => sim_foldK t (PipeEntryRule.sim_setK' hs (hk p List.mem_cons_self)) (fun q hq => hk q (List.mem_cons_of_mem _ hq))

theorem k_foldK : ∀ (ks : List (Nat × AB)) (A : AS), (ks.foldl (fun A p => A.setK p.1 p.2) A).k = A.k
  | [], _ => rfl
  | p :: t, A => (k_foldK t (A.setK p.1 p.2)).trans rfl

/-- walk 1 starts: the state of the frame's start, with the master timer control followed, the low bit of the pause byte, and the bytes of `ks` known -/
theorem start_liveS {ks : List (Nat × AB)} (hO : ctrlCheckS C ks = true) (hE : C.E.pad = AB.top) {m : Machine} {i : UInt8} (h0 : FrameStart C.G C.E m)
    (hks : ∀ p ∈ ks, p.2.mem (m.ram.get! p.1)) : ∃ A, CtrlKeep.LiveR C (m.frame, m.ram.get! C.E.rkI) A (trace m i 0) := by
  simp only [ctrlCheckS, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h00⟩, h01⟩, h10⟩, h11⟩ := hO
  obtain ⟨b, hs⟩ := sim_startG hE h0
  have hs2 := LagFrames.sim_rk hs rfl
  have hs3 : Sim C.E (m.frame, m.ram.get! C.E.rkI) (startL C.G b) (trace m i 0) := { hs2 with pad := by rw [hE]; exact mem_top _ }
  have hs4 : Sim C.E (m.frame, m.ram.get! C.E.rkI) (CtrlKeep.startP C.G C.pz b (m.ram.get! C.pz &&& 1 != 0)) (trace m i 0) :=
    PipeEntryRule.sim_setK' hs3 (CtrlKeep.low_mem (m.ram.get! C.pz))
  have hs5 : Sim C.E (m.frame, m.ram.get! C.E.rkI) (startS C.G C.pz ks b (m.ram.get! C.pz &&& 1 != 0)) (trace m i 0) := sim_foldK ks hs4 hks
  generalize (m.ram.get! C.pz &&& 1 != 0) = p at hs5
  refine ⟨_, hs5, ?_, fuelG, ?_⟩
  · show (ks.foldl (fun A p => A.setK p.1 p.2) (CtrlKeep.startP C.G C.pz b p)).k = 0
    rw [k_foldK]
    rfl
  cases b <;> cases p
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **Walk 1, the whole frame** (as `TimerZero.cut_or_endT`, from a start with the bytes of `ks` known): the frame comes to the cut, a first time, with
`atCut` and `after`, or it ends with `endR` -/
theorem cut_or_endS {ks : List (Nat × AB)} (hO : ctrlCheckS C ks = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray) (hE : C.E.pad = AB.top)
    {m : Machine} {i : UInt8} (h0 : FrameStart C.G C.E m) (hks : ∀ p ∈ ks, p.2.mem (m.ram.get! p.1)) (hcl : ∀ n, FrameKeep.CleanK C.G C.q (trace m i n)) :
    (∃ k, (trace m i k).pc = C.cut ∧ (trace m i k).frame = m.frame ∧ (∀ j, j < k → (trace m i j).pc ≠ C.cut) ∧
      ∃ B, CtrlKeep.atCut C B = true ∧ C.after B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (trace m i k)) ∨
    ((∀ j, (trace m i j).frame = m.frame → (trace m i j).pc ≠ C.cut) ∧ ∃ B, CtrlKeep.endR C B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (frame m i)) := by
  have hO' := hO
  simp only [ctrlCheckS, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hO'
  obtain ⟨⟨⟨⟨⟨⟨_, hidle⟩, htab⟩, _⟩, _⟩, _⟩, _⟩ := hO'
  obtain ⟨A0, hl0⟩ := start_liveS hO hE h0 hks (i := i)
  have hp0 : (trace m i 0).pc ≠ C.cut := by
    show m.pc ≠ C.cut
    rw [h0.pc]
    exact fun h => hidle h.symm
  have key : ∀ j, (∃ A, CtrlKeep.LiveR C (m.frame, m.ram.get! C.E.rkI) A (trace m i j) ∧ (trace m i j).frame = m.frame ∧ m.fdot + 3 * j ≤ (trace m i j).fdot ∧
        ∀ j', j' ≤ j → (trace m i j').pc ≠ C.cut) ∨
      (∃ k, k ≤ j ∧ (trace m i k).pc = C.cut ∧ (trace m i k).frame = m.frame ∧ (∀ j', j' < k → (trace m i j').pc ≠ C.cut) ∧
        ∃ B, CtrlKeep.atCut C B = true ∧ C.after B = true ∧ Sim C.E (m.frame, m.ram.get! C.E.rkI) B (trace m i k)) ∨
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
        rcases CtrlKeep.live_stepR htab hkl hops h1 (hcl j) with ⟨A', a1, a2, a3, a4⟩ | ⟨a1, a2, _, B, b1, b2, b3⟩ | ⟨a1, B, a2, a3⟩
        · rw [← e] at a1 a2 a3 a4
          refine Or.inl ⟨A', a1, a2.trans h2, by omega, fun j' hj' => ?_⟩
          by_cases h5 : j' ≤ j
          · exact h4 j' h5
          · rw [show j' = j + 1 by omega]
            exact a3
        · rw [← e] at a1 a2 b3
          exact Or.inr (Or.inl ⟨j + 1, Nat.le_refl _, a2, a1.trans h2, fun j' hj' => h4 j' (by omega), B, b1, b2, b3⟩)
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

section Frame
variable {m0 : Machine}

theorem sI_lt : sI sy m0 < 2048 := FrameModel.I_lt _

/-- **Walk 1 with the timer known**: a frame in control that starts with the master timer control 0 and the timer `t` comes to the player's routine with the
timer `decT t` -/
theorem side_cutS {t : UInt8} (hc : ctrlCheckS (cfgS sy m0 t) (ksOf sy m0 t) = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (htc : m.ram.get! (TimerZero.tcI sy) = 0) (hs : m.ram.get! (sI sy m0) = t)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) {k : Nat}
    (hk : (trace m i k).pc = sy.PlayerCtrlRoutine) (hf : (trace m i k).frame = m.frame)
    (hfirst : ∀ j, j < k → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) : (trace m i k).ram.get! (sI sy m0) = decT t := by
  have hks : ∀ p ∈ ksOf sy m0 t, p.2.mem (m.ram.get! p.1) := by
    intro p hp
    simp only [ksOf, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with e | e <;> subst e
    · show m.ram.get! (TimerZero.tcI sy) &&& 0xFF = (0 : UInt8) &&& 0xFF
      rw [htc]
    · show m.ram.get! (sI sy m0) &&& 0xFF = t &&& 0xFF
      rw [hs]
  rcases cut_or_endS (C := cfgS sy m0 t) hc rfl rfl rfl (CtrlKeep.cfg_start (tableS sy m0 t) (TimerZero.tcI sy) true h0) hks hcl with ⟨k₀, a1, a2, a3, B, _, hB, hsB⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = k := by
      rcases Nat.lt_trichotomy k₀ k with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd hk (a3 k h)
    subst hk0
    change knownIs B (sI sy m0, decT t) = true at hB
    simp only [knownIs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hB
    rw [PipeEntryRule.known_eq hB.1.2 (hsB.ram _ sI_lt)]
    exact hB.2
  · exact absurd hk (hno k hf)

/-- **Walk 3, one frame** (as `PushTimer.pix_end`): with the hypotheses of `EdgeStep.keep_r`, the frame comes to the scroll handler's call at `kq`; if from there
each instruction of the frame meets `PositionKeep.PosW` (the field `posW`) and `PushTimer.SideW` at the stores that may reach the timer (`PushTimer.NearW`),
then the frame ends with the timer of `kq`, or with the timer at the push's value and the speed 0. `hc`, `hr`, `hst` are checks on the ROM. -/
theorem side_end (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hr : check3 sy m0 v = true) (hst : PositionWriters.offStack sy = true) {m : Machine}
    {i : UInt8} (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      ((∀ j, kq ≤ j → (trace m i j).frame = m.frame → PositionKeep.PosW sy m0 (trace m i j) ∧ (PushTimer.NearW sy m0 (trace m i j) → PushTimer.SideW sy m0 (trace m i j))) →
        (frame m i).ram.get! (sI sy m0) = (trace m i kq).ram.get! (sI sy m0) ∨
          ((frame m i).ram.get! (sI sy m0) = PushTimer.pushT sy m0 ∧ (frame m i).ram.get! (vI sy) = 0)) := by
  simp only [check3, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨h256, hne3⟩, _⟩, hp1⟩, hp2⟩, hp4⟩ := hr
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp4
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp4
  generalize AfterKeep.q1Search sy m0 v cuts = P at hp1 hp2 hp4
  rcases CtrlKeep.cut_or_end2 (C := cfgPSB sy m0 v q (AfterKeep.q1Cfg sy m0 v P) (sbCfg sy m0 P.stops.toList))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P) (FrameKeep.ctlI sy) sy.PlayerSubs (atSB sy m0 (sbCfg sy m0 P.stops.toList)) FrameKeep.fuelK
        (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, fun hp => ?_⟩
    have hcp : ∀ j, kq ≤ j → (trace m i j).frame = m.frame → EdgeStep.cutPos sy m0 (trace m i j).pc = false := by
      intro j hj hfj
      have W := (hp j hj hfj).1.1
      have hpg := StepPrg.trace_prg m i j
      have e1 : (trace m i j).prg = m0.prg := hpg.1.trans h0.prg
      have e2 : (trace m i j).prgMask = m0.prgMask := hpg.2.trans h0.mask
      rw [e1, e2] at W
      unfold EdgeStep.cutPos
      cases hs : FrameKeep.storesTo (PositionWriters.posI sy) m0.prg m0.prgMask (trace m i j).pc with
      | false => rfl
      | true => rw [W hs]; rfl
    have hs2 : Sim (sbCfg sy m0 P.stops.toList).E ((m.frame, (2 : UInt8)).1, (trace m i kq).ram.get! (sI sy m0)) (rkOn Bq) (trace m i kq) :=
      AfterKeep.sim_rkOn hsq
    have hend := PushTimer.endKS (C := sbCfg sy m0 P.stops.toList) CollideKeep.cov_rkOff hp4 rfl rfl hne3 hatq hs2 hfq hdq ?_ hx'
      (fun j hj hfj => hcp j hj hfj)
    · obtain ⟨B₂, hfin, hs₂⟩ := hend.1
      change ((B₂.rk && !B₂.spent) || (PushTimer.eqAt (sI sy m0) (PushTimer.pushT sy m0) B₂ && PushTimer.eqAt (vI sy) 0 B₂)) = true at hfin
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hfin
      rcases hfin with ⟨hr1, hr2⟩ | ⟨h1, h2⟩
      · left
        have e := hs₂.rkv hr1
        rw [if_neg (by simp [hr2])] at e
        exact e
      · right
        simp only [PushTimer.eqAt, Bool.and_eq_true, beq_iff_eq] at h1 h2
        have hvl : vI sy < 2048 := PipeTransitionAll.mask_lt _
        refine ⟨?_, ?_⟩
        · rw [PipeEntryRule.known_eq h1.1 (hs₂.ram _ sI_lt)]
          exact h1.2
        · rw [PipeEntryRule.known_eq h2.1 (hs₂.ram _ hvl)]
          exact h2.2
    · intro j hj hfj A hsA' hokA
      have W := hp j hj hfj
      have hpx : ∀ t, PipeWrites.wTarget (PipeWrites.opAt (trace m i j)) (trace m i j) = some t → t < 0x2000 → (t &&& 0x7FF).toNat ∉ PushTimer.pixI sy m0 := by
        intro t ht hlt
        obtain ⟨n1, p1, p2, p3, i1⟩ := PushTimer.okS_spec hsA' hokA (PushTimer.wTarget_ops ht)
        exact PushTimer.posW_plain W.1 hst n1 hsA'.halted p1 p2 p3 i1 ht hlt
      have hW := PushTimer.sideW_of_near h256 hsA' hokA W.2
      exact ⟨PushTimer.cleanS_of (hcl j) hW hpx, PushTimer.sideWL_of hW hpx⟩
  · exact absurd harr (hno n₀ hf0)

theorem sub1_toNat {x : UInt8} (h : 1 ≤ x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  rw [UInt8.toNat_sub_of_le]
  · rfl
  · rw [UInt8.le_iff_toNat_le]
    exact h

/-- **Walks 1 and 2: the timer at the scroll handler's call is below the push's value**, on a frame that starts with the master timer control 0 and the timer at
most the push's value -/
theorem side_subs (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (h1c : check1 sy m0 = true) (hsc : SideTimer.sideCheck sy m0 = true)
    (hpl : PlaceKeep.placeCheck sy m0 v = true) (hpt : 2 ≤ (PushTimer.pushT sy m0).toNat) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m)
    (htc : m.ram.get! (TimerZero.tcI sy) = 0) (hs : (m.ram.get! (sI sy m0)).toNat ≤ (PushTimer.pushT sy m0).toNat) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    ((trace m i k).ram.get! (sI sy m0)).toNat < (PushTimer.pushT sy m0).toNat := by
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have e2 := PlaceKeep.keep_place hc hpl h0 hcl hx hv harr hf0 hfirst hk hpc hb (sI sy m0) List.mem_cons_self
  rw [e2]
  simp only [check1, Bool.and_eq_true] at h1c
  by_cases h00 : m.ram.get! (sI sy m0) = 0
  · have e := side_cutS h1c.1 h0 htc h00 hclK harr hf0 hfirst
    rw [e]
    show (decT 0).toNat < _
    have e0 : (decT 0).toNat = 0 := rfl
    rw [e0]
    omega
  · by_cases h16 : m.ram.get! (sI sy m0) = PushTimer.pushT sy m0
    · have e := side_cutS h1c.2 h0 htc h16 hclK harr hf0 hfirst
      rw [e]
      unfold decT
      have hne : (PushTimer.pushT sy m0 == 0) = false := by
        cases e0 : (PushTimer.pushT sy m0 == 0)
        · rfl
        · rw [beq_iff_eq] at e0
          rw [e0] at hpt
          exact absurd hpt (by decide)
      rw [hne]
      simp only [Bool.false_eq_true, if_false]
      rw [sub1_toNat (by omega)]
      omega
    · have hne0 : 1 ≤ (m.ram.get! (sI sy m0)).toNat := by
        rcases Nat.eq_zero_or_pos (m.ram.get! (sI sy m0)).toNat with e | e
        · exact absurd (UInt8.toNat_inj.1 (by rw [e]; rfl)) h00
        · exact e
      have hlt : (m.ram.get! (sI sy m0)).toNat < (PushTimer.pushT sy m0).toNat := by
        rcases Nat.lt_or_ge (m.ram.get! (sI sy m0)).toNat (PushTimer.pushT sy m0).toNat with e | e
        · exact e
        · exact absurd (UInt8.toNat_inj.1 (by omega)) h16
      rcases SideTimer.side_at hsc h0 hclK harr hf0 hfirst with e | e
      · rw [show SideTimer.sideI sy m0 = sI sy m0 from rfl] at e
        rw [e]
        exact hlt
      · rw [show SideTimer.sideI sy m0 = sI sy m0 from rfl] at e
        rw [e, sub1_toNat hne0]
        omega

/-- **One frame in control that comes to the player's routine, from the master timer control 0 and the timer at most the push's value**: it ends with the timer at
most the push's value, and if it ends with the push's value it ends with the speed 0. The hypotheses are those of `PushTimer.pix_end` (with `PositionKeep.PosW`
and `PushTimer.SideW` at the stores that may reach the timer, from the scroll handler's call on), and the checks of walk 1 (`check1`, `SideTimer.sideCheck`),
walk 2 (`PlaceKeep.placeCheck`) and walk 3 (`check3`). -/
theorem frame_side (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (h1c : check1 sy m0 = true) (hsc : SideTimer.sideCheck sy m0 = true)
    (hpl : PlaceKeep.placeCheck sy m0 v = true) (hr : check3 sy m0 v = true) (hpt : 2 ≤ (PushTimer.pushT sy m0).toNat)
    (hst : PositionWriters.offStack sy = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m)
    (htc : m.ram.get! (TimerZero.tcI sy) = 0) (hs : (m.ram.get! (sI sy m0)).toNat ≤ (PushTimer.pushT sy m0).toNat) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hp : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame →
      PositionKeep.PosW sy m0 (trace m i n) ∧ (PushTimer.NearW sy m0 (trace m i n) → PushTimer.SideW sy m0 (trace m i n))) :
    ((frame m i).ram.get! (sI sy m0)).toNat ≤ (PushTimer.pushT sy m0).toNat ∧
      ((frame m i).ram.get! (sI sy m0) = PushTimer.pushT sy m0 → (frame m i).ram.get! (vI sy) = 0) := by
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  obtain ⟨kq, hkq, hqq, _, hbq, H⟩ := side_end hc hr hst h0 hcl hx hv harr hf0 hfirst
  have hlt := side_subs hc h1c hsc hpl hpt h0 hclF hx hv htc hs harr hf0 hfirst (Nat.le_of_lt hkq) hqq hbq
  rcases H (fun j hj hfj => hp kq j (Nat.le_of_lt hkq) hj hqq hfj) with e | ⟨e1, e2⟩
  · rw [e]
    refine ⟨Nat.le_of_lt hlt, fun h => ?_⟩
    rw [h] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  · rw [e1]
    exact ⟨Nat.le_refl _, fun _ => e2⟩

end Frame

/-! ## From the speed 0: one frame of `hstep` -/

section V0
open Potential (HS HIn hstep inD inputs Facts phi V w stepOk phi_ge)

/-- **One frame of `hstep` from the speed 0 leaves the speed at most 16** (so the move is at most 16·16 = 256, 1 px): the potential `Φ = |V| + w` of
`Potential` rises by at most `g_fast` in a frame (`Potential.Facts`), `Φ` of a state with the speed 0 is its subspeed plus at most `2·c`, and
`256·v ≤ |V| ≤ Φ`; `v0Check` is 255 + 2·c + g_fast < 17·256 -/
theorem v0_step {m : Machine} (F : Facts sy m) (hv : v0Check sy m = true) {s : HS} (hD : inD sy s = true) (h0 : s.v = 0) {i : HIn} (hi : i ∈ inputs) :
    sbyte (hstep sy m s i).v ≤ 16 := by
  have h := F.check s hD i hi
  generalize ht : hstep sy m s i = t at h ⊢
  simp only [stepOk, ht, Bool.and_eq_true, decide_eq_true_eq] at h
  have hfast := h.1.1.2
  have hpt := phi_ge F t
  have hcn := F.c_nonneg
  have hv' : 255 + 2 * Potential.c sy m + Potential.gFast sy m < 17 * 256 := by simpa [v0Check] using hv
  have hVt : 256 * sbyte t.v ≤ ((V t).natAbs : Int) := by
    have : (0 : Int) ≤ (t.f.toNat : Int) := by omega
    unfold V
    omega
  have hVs : V s = (s.f.toNat : Int) := by
    unfold V
    rw [h0]
    show 256 * sbyte 0 + _ = _
    have : sbyte 0 = 0 := by decide
    rw [this]
    omega
  have hws : w sy m s ≤ 2 * Potential.c sy m := by
    unfold w
    split
    · split <;> omega
    · split <;> omega
  have hps : phi sy m s ≤ 255 + 2 * Potential.c sy m := by
    unfold phi
    rw [hVs]
    have := s.f.toNat_lt
    omega
  omega

end V0

end Smbrta.SideBound
