import Theorems.RoomVert
import Theorems.ImpedePosition
import Theorems.ClampSide
import Theorems.PositionKeep
import Theorems.StepPrg

/-! # The position after the end of the move, on a frame of the room (round 38)

After the end of the move (`PlayerSubs`, the machine `Q`) two routines may move the player: the scroll handler's clamp at the screen's edge (`KeepOnscr`) and the push of
the collision routine (`ImpedePlayerMove`), which moves him one pixel. Here a walk of one whole frame of the room (the abstract machine of `RoomMap`, as
`RoomSpeedKeep`'s walk) follows the frame from `Q` to its end, in phases (the list `log` of its states):

* `[1]`, from `Q` to the routine of the offscreen bits (`ClampSide.places.chk`): no step writes the position, the speed or the two edges of the screen;
* at the routine of the offscreen bits the state is split by the player's page and pixel: one piece for each pair with which the clamp's choice
  (`ClampSide.selM`, read from the two edges that the walk knows) chooses nothing, each with the pair known (`[7, x, p]`), and one piece for the rest (`[9]`);
  with the pair known the walk decides the routine's branches, and no step writes the position or the speed up to the scroll handler's return;
* `[5, 5]`, from the scroll handler's return to the push's entry: no step writes the position or the speed, and none is inside the push;
* `[6, 6]`, after a step that may write the speed with no push before (as on the path of the timer's end, after the player's routine): no step writes the position,
  and the push does not come;
* `[2, 2]`, inside the push (from its entry to the first instruction outside it); at the entry no interrupt is pending, bit 7 of the PPU's control is known 0, and
  the return address is known and outside the push;
* `[3, 3]`, after the push: no step writes the position, and none is inside the push again.

The frame comes to `Q` once (`pre`), and does not end inside the push (`finP`); a state at the split that does not know the edges, or (round 39) whose known edges
are not the room's (`RoomJoin.edgesRef`, `edgesR`), is marked `[8]`, which fails.

On the machines (`after_QP`): a frame that comes to `Q`, where the clamp chooses nothing, ends with the position of `Q`, or with the position of `Q` plus `256·δ`
modulo `2²⁴`, where `δ` is the push's step (`ImpedePosition.routine_return`): −1, 0, or 1 from a speed at most 0 (`RoomJoin.CollideM`). The pieces `[9]` are the frames where the clamp
chooses something at `Q`. Since round 39 the same holds when the clamp chooses nothing for his page and pixel at `Q` with the room's edges (`RoomJoin.selR`): at the
split the edges are the room's, and the routine of the offscreen bits reads the pixel and the page of `Q` (page `1-1/c-7-8-8-RoomQuiet.md`). There is no game data
in this file. Page: `1-1/c-7-8-7-RoomPush.md`.
-/

namespace Smbrta.RoomPush

open PipeTransition (frame)
open PipeTransitionAll (Names go)
open TaintRun
open PipeEntryRule (trace nxt frame_trace trace_stop)
open ScreenPage (Places SiteOK PlacesOK CfgS RoomCond)
open RoomVert (Ph walkV OKV I sim_bits trace_succ start_of_room erase_keep)

/-! ## The walk -/

/-- the places of the walk, from the program: the end of the move, the routine of the offscreen bits, the scroll handler's return, the push's entry and its
return instruction, and the bytes -/
structure Spots where
  q : UInt16
  chk : UInt16
  sret : UInt16
  ip : UInt16
  ipr : UInt16
  /-- the clamp's places (its choice), with the position's pixel, page and fraction, and the speed -/
  cl : ClampSide.Places
  /-- (round 39) the room's edges (`RoomJoin.edgesRef`): the left pixel, the right pixel, the left page, the right page -/
  e0 : UInt8
  e1 : UInt8
  p0 : UInt8
  p1 : UInt8
  deriving Inhabited

def spotsOf (sy : Syms) (m0 : Machine) : Spots :=
  let C := ClampSide.places sy m0
  let e := RoomJoin.edgesRef sy m0
  { q := sy.PlayerSubs, chk := C.chk, sret := sy.PlayerSubs + 3, ip := sy.ImpedePlayerMove, ipr := (ImpedePosition.sites sy m0).ret, cl := C,
    e0 := e.1, e1 := e.2.1, p0 := e.2.2.1, p1 := e.2.2.2 }

/-- the push's code: from its entry to its return instruction -/
def inB (D : Spots) (p : UInt16) : Bool := decide (D.ip ≤ p) && decide (p ≤ D.ipr)

/-- the position and the speed -/
def posS (D : Spots) : List Nat := [D.cl.x, D.cl.page, D.cl.frac, D.cl.speed]
/-- the position -/
def posB (D : Spots) : List Nat := [D.cl.x, D.cl.page, D.cl.frac]
/-- the position, the speed and the two edges: what the clamp's choice reads (`ClampSide.W0`) -/
def posW (D : Spots) : List Nat := ClampSide.W0 D.cl

/-- the clamp's choice from the bytes it reads: the player's pixel and page, the edges' pixels and pages (as `ClampSide.selM`) -/
def selV (E : FrameModel.Rom) (C : ClampSide.Places) (x pg ex0 ex1 ep0 ep1 : UInt8) : Option UInt8 :=
  let bR := ClampSide.sideBits E C 1 ex1 x ep1 pg
  if bR != 0 then ClampSide.selOf C bR else ClampSide.selOf C (ClampSide.sideBits E C 0 ex0 x ep0 pg)

theorem selM_selV (E : FrameModel.Rom) (C : ClampSide.Places) (R : Machine) :
    ClampSide.selM E C R = selV E C (R.ram.get! C.x) (R.ram.get! C.page) (R.ram.get! (ClampSide.eX C 0)) (R.ram.get! (ClampSide.eX C 1))
      (R.ram.get! (ClampSide.eP C 0)) (R.ram.get! (ClampSide.eP C 1)) := rfl

/-- the pairs (page, pixel) with which the clamp chooses nothing, for the edges of `A` -/
def quiet (E : FrameModel.Rom) (C : ClampSide.Places) (A : AS) : List (UInt8 × UInt8) :=
  let e0 := (A.getK (ClampSide.eX C 0)).v
  let e1 := (A.getK (ClampSide.eX C 1)).v
  let p0 := (A.getK (ClampSide.eP C 0)).v
  let p1 := (A.getK (ClampSide.eP C 1)).v
  (List.range 256).flatMap fun pg => (List.range 256).filterMap fun x =>
    if selV E C x.toUInt8 pg.toUInt8 e0 e1 p0 p1 == none then some (pg.toUInt8, x.toUInt8) else none

/-- the edges are known -/
def edgesK (C : ClampSide.Places) (A : AS) : Bool :=
  (A.getK (ClampSide.eX C 0)).isK && (A.getK (ClampSide.eX C 1)).isK && (A.getK (ClampSide.eP C 0)).isK && (A.getK (ClampSide.eP C 1)).isK

/-- (round 39) the edges that the state knows are the room's (`Spots.e0` to `Spots.p1`) -/
def edgesR (D : Spots) (A : AS) : Bool :=
  (A.getK (ClampSide.eX D.cl 0)).v == D.e0 && (A.getK (ClampSide.eX D.cl 1)).v == D.e1 && (A.getK (ClampSide.eP D.cl 0)).v == D.p0 &&
    (A.getK (ClampSide.eP D.cl 1)).v == D.p1

/-- the piece of a pair: the pixel and the page known -/
def pieceOf (D : Spots) (A : AS) (pg x : UInt8) : AS :=
  { (A.setK D.cl.x (AB.known x)).setK D.cl.page (AB.known pg) with log := [7, x.toNat, pg.toNat] }

/-- the split at the routine of the offscreen bits (since round 39 the known edges must be the room's) -/
def split (E : FrameModel.Rom) (D : Spots) (A : AS) : List AS :=
  if edgesK D.cl A && edgesR D A then (quiet E D.cl A).map (fun p => pieceOf D A p.1 p.2) ++ [{ A with log := [9] }] else [{ A with log := [8] }]

/-- the step keeps the bytes of `l`: it is the erase of a coin (which writes in the block buffers), or `StepWrites.keepOK` -/
def keepL (E : Env) (P : Places) (l : List Nat) (A : AS) : Bool :=
  (A.pc == P.erase && !A.nmi) || StepWrites.keepOK E (fun i => l.contains i) A

/-- the zone: the phases of the frame -/
def zoneP (E : FrameModel.Rom) (En : Env) (P : Places) (D : Spots) (A : AS) : List AS :=
  if !A.spent then
    (if A.pc == D.q && A.log.isEmpty then [{ A with spent := true, log := [1] }] else [A])
  else if A.log == [1] then
    (if A.pc == D.chk then split E D A else [A])
  else if A.log.head? == some 7 && A.log.length == 3 then
    (if A.pc == D.sret then [{ A with log := [5, 5] }] else [A])
  else if A.log == [5, 5] then
    (if A.pc == D.ip then [{ A with log := [2, 2] }] else if keepL En P [D.cl.speed] A then [A] else [{ A with log := [6, 6] }])
  else if A.log == [2, 2] then
    (if inB D A.pc then [A] else [{ A with log := [3, 3] }])
  else [A]

/-- at the push's entry: no interrupt pending, bit 7 of the PPU's control known 0, the return address known and outside the push -/
def entryOK (D : Spots) (A : AS) : Bool :=
  !A.nmi && A.ppuCtrl.k &&& 0x80 == 0x80 && A.ppuCtrl.v &&& 0x80 == 0 && PositionWriters.retOK (inB D) A

/-- what the walk asks of each piece -/
def okP (E : Env) (P : Places) (D : Spots) (A : AS) : Bool :=
  if !A.spent then true
  else if A.log == [1] then A.pc != D.sret && keepL E P (posW D) A
  else if A.log.head? == some 7 && A.log.length == 3 then keepL E P (posS D) A
  else if A.log == [5, 5] then !inB D A.pc && keepL E P (posS D) A
  else if A.log == [2, 2] then (A.pc != D.ip || entryOK D A)
  else if A.log == [3, 3] then !inB D A.pc && keepL E P (posB D) A
  else if A.log == [6, 6] then !inB D A.pc && keepL E P (posB D) A
  else A.log != [8]

/-- the walk's phases -/
def phP (E : FrameModel.Rom) (En : Env) (P : Places) (D : Spots) : Ph where
  zone := zoneP E En P D
  pre := fun A => !(A.pc == D.q && A.spent)
  ok := okP En P D

/-- at the frame's end: not inside the push, and not at the end of the move -/
def finP (D : Spots) (B : AS) : Bool := B.log != [2, 2] && B.pc != D.q

/-- the position, the speed and the two edges are not in the block buffers -/
def apartP (D : Spots) (P : Places) : Bool :=
  (posW D).all fun i => decide (i < P.bufLo) || decide (P.bufLo + P.bufN ≤ i)

section
open ScreenPage (placesR envR refR aidsOf)

/-- the walk from the end of the move, on the room -/
abbrev cfgP (sy : Syms) (nm : Names) (m0 : Machine) : CfgS :=
  RoomVert.cfgOfV sy (phP (FrameModel.Rom.of m0) (envR sy nm m0) (placesR sy nm m0) (spotsOf sy m0)) (finP (spotsOf sy m0)) (placesR sy nm m0) (aidsOf sy nm m0)
    (envR sy nm m0) (refR m0) (RoomMap.knownT sy nm m0)

/-- the check of the walk -/
def checkP (sy : Syms) (nm : Names) (m0 : Machine) : Bool :=
  RoomVert.walkCheckV sy (phP (FrameModel.Rom.of m0) (envR sy nm m0) (placesR sy nm m0) (spotsOf sy m0)) (finP (spotsOf sy m0)) (placesR sy nm m0)
    (aidsOf sy nm m0) (envR sy nm m0) (refR m0) (RoomMap.knownT sy nm m0)

/-- the search of the walk, for the program: the number of failures, the first failing state's address and list, the states at the frame's end, those refused
by `finP`, and the number of table states with each phase -/
def searchP (sy : Syms) (nm : Names) (m0 : Machine) : Nat × Option (UInt16 × List Nat) × Nat × Nat × List (List Nat × Nat) :=
  let X := RoomVert.searchOfV sy (phP (FrameModel.Rom.of m0) (envR sy nm m0) (placesR sy nm m0) (spotsOf sy m0)) (placesR sy nm m0) (aidsOf sy nm m0)
    (envR sy nm m0) (refR m0) (RoomMap.knownT sy nm m0)
  let bad := X.ends.filter fun B => !finP (spotsOf sy m0) B
  let tab := X.done.toList.map (·.2)
  let kinds : List (List Nat) := [[], [1], [7], [9], [5, 5], [6, 6], [2, 2], [3, 3]]
  let cnt := kinds.map fun k => (k, (tab.filter fun A => if k == [7] then A.log.head? == some 7 else A.log == k).length)
  (X.fails, X.firstFail.map (fun A => (A.pc, A.log)), X.ends.size, bad.size, cnt)

/-- for the program: what fails at the first failing state of the search (pre, the pieces' `ok`, the steps) -/
def diagP (sy : Syms) (nm : Names) (m0 : Machine) : String :=
  let Ph' := phP (FrameModel.Rom.of m0) (envR sy nm m0) (placesR sy nm m0) (spotsOf sy m0)
  let P := placesR sy nm m0
  let E := envR sy nm m0
  let X := RoomVert.searchOfV sy Ph' P (aidsOf sy nm m0) E (refR m0) (RoomMap.knownT sy nm m0)
  match X.firstFail with
  | none => "no failure"
  | some A =>
    let pieces := (ScreenPage.preS P (ScreenPage.clampS P A)).flatMap Ph'.zone
    let oks := pieces.map fun A₁ => (A₁.log, Ph'.ok A₁, (RoomMap.stepT P E (aRows E).toArray A₁).map Option.isSome)
    let D := spotsOf sy m0
    let kp := pieces.map fun A₁ => (StepWrites.keepOK E (fun i => (posS D).contains i) A₁, A₁.pc == P.erase, A₁.nmi)
    s!"pc {A.pc} log {A.log} spent {A.spent} pre {Ph'.pre A}; pieces (log, ok, steps) {oks}; keepOK posS, erase, nmi {kp}; op {E.prg.get! (A.pc &&& E.mask).toNat} {E.prg.get! ((A.pc + 1) &&& E.mask).toNat}; x {(A.x.v, A.x.k)} y {(A.y.v, A.y.k)}"

end

/-! ## The walk with a choice of piece -/

section
variable {Z : Ph} {C : CfgS} {Fu : Nat} {F : Nat × UInt8}
open RoomVert (LiveV live_stepV pre_of_live)

/-- **`RoomVert.frame_of_walkV` with the piece of the zone chosen by the fact**: `Φ j b l` speaks of the machine after `j` instructions; at each instruction some
piece of `zone` that covers the machine keeps it, when the piece meets `ok`. Then it holds at every instruction of the frame and at the frame's end. -/
theorem frame_of_walkC (Φ : Nat → Bool → List Nat → Prop) (hO : PlacesOK C.E C.P) (ht : C.t.all (walkV Z C Fu) = true) (hops : C.ops = (aRows C.E).toArray)
    (hT : 2 ≤ F.2.toNat) (hp : C.E.pad = AB.top)
    {S : AS} {m : Machine} {i : UInt8} (hw : walkV Z C Fu S = true) (hs : Sim C.E F S m) (hk : ∀ j, SiteOK C.P (trace m i j))
    (h0 : Φ 0 S.spent S.log)
    (hzs : ∀ j (A' : AS), Φ j A'.spent A'.log → Sim C.E F A' (trace m i j) → (trace m i j).frame = m.frame → A'.rk = false →
       ∃ A₁ ∈ Z.zone A', Sim C.E F A₁ (trace m i j) ∧ (Z.ok A₁ = true → Φ (j + 1) A₁.spent A₁.log)) :
    (∀ j, (trace m i j).frame = m.frame → ∃ A, Sim C.E F A (trace m i j) ∧ Z.pre A = true ∧ Φ j A.spent A.log) ∧
    ∃ J, (trace m i J).frame = m.frame + 1 ∧ (∀ j, j < J → (trace m i j).frame = m.frame) ∧ frame m i = trace m i J ∧
      ∃ B, C.fin B = true ∧ Sim C.E F B (trace m i J) ∧ Φ J B.spent B.log := by
  have hs0 : Sim C.E F S { m with pad := smbToPad i } := { hs with pad := by rw [hp]; exact mem_top _ }
  have key : ∀ j, (∃ A, LiveV Z C F A (trace m i j) ∧ (∀ j', j' ≤ j → (trace m i j').frame = m.frame) ∧ m.fdot + 3 * j ≤ (trace m i j).fdot ∧
        Φ j A.spent A.log) ∨
      (∃ J, J ≤ j ∧ (trace m i J).frame = m.frame + 1 ∧ (∀ j', j' < J → (trace m i j').frame = m.frame) ∧ trace m i j = trace m i J ∧
        ∃ B, C.fin B = true ∧ Sim C.E F B (trace m i J) ∧ Φ J B.spent B.log) := by
    intro j
    induction j with
    | zero => exact Or.inl ⟨S, ⟨hs0, Fu, hw⟩, fun j' hj' => by rw [show j' = 0 by omega]; rfl, Nat.le_refl _, h0⟩
    | succ j ih =>
      have e : trace m i (j + 1) = nxt (m.frame + 1) (trace m i j) := rfl
      rcases ih with ⟨A, h1, h2, h4, h5⟩ | ⟨J, h1, h2, h3, h4, B, h5⟩
      · have h3 := h2 j (Nat.le_refl _)
        have hh := h1.1.halted
        have hc : ¬ (((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true) := by
          simp [h3, hh]
        have e2 : trace m i (j + 1) = (go step (trace m i j)).2 := by
          rw [e]
          simp only [nxt, if_neg hc]
        obtain ⟨A', a1, a2, a3, a4, a5⟩ := live_stepV hO ht hops hT h1 (hk j) (by rw [← e2]; exact hk (j + 1))
        obtain ⟨A₁, b1, b2, hΦ⟩ := hzs j A' (by rw [a2, a3]; exact h5) a1 h3 a4
        obtain ⟨c1, _, c3⟩ := a5 A₁ b1 b2
        have hΦ' := hΦ c1
        rw [e2]
        rcases c3 with ⟨A'', d1, _, d3, d4, d5, d6⟩ | ⟨d1, B, d2, d3, d4, d5⟩
        · refine Or.inl ⟨A'', d1, fun j' hj' => ?_, by omega, by rw [d3, d4]; exact hΦ'⟩
          rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
          · exact h2 j' (by omega)
          · rw [show j' = j + 1 by omega, e2, d5, h3]
        · refine Or.inr ⟨j + 1, Nat.le_refl _, by rw [e2, d1, h3], fun j' hj' => h2 j' (by omega), by rw [e2], B, d2, by rw [e2]; exact d5, ?_⟩
          rw [d3, d4]
          exact hΦ'
      · have hc : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by
          rw [h4]
          simp [h2]
        have e2 : trace m i (j + 1) = trace m i j := by
          rw [e]
          simp only [nxt, if_pos hc]
        exact Or.inr ⟨J, by omega, h2, h3, by rw [e2, h4], B, h5⟩
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases key j with ⟨A, h1, _, _, h5⟩ | ⟨J, h1, h2, _, h4, _⟩
    · exact ⟨A, h1.1, (pre_of_live h1).1, h5⟩
    · rw [h4, h2] at hj
      omega
  · rcases key fuelPerFrame with ⟨A, h1, _, h4, _⟩ | ⟨J, _, h2, h3, h4, B, h5⟩
    · exfalso
      have a1 := h1.1.hi
      have a2 := h1.1.lim
      have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
      omega
    · exact ⟨J, h2, h3, by rw [frame_trace, h4], B, h5⟩

end

/-! ## What the walk carries -/

/-- two machines agree on the bytes of `l` -/
def Same (l : List Nat) (a b : Machine) : Prop := ∀ k ∈ l, a.ram.get! k = b.ram.get! k

theorem Same.trans {l : List Nat} {a b c : Machine} (h1 : Same l a b) (h2 : Same l b c) : Same l a c := fun k hk => (h1 k hk).trans (h2 k hk)
theorem Same.symm {l : List Nat} {a b : Machine} (h : Same l a b) : Same l b a := fun k hk => (h k hk).symm
theorem Same.refl (l : List Nat) (a : Machine) : Same l a a := fun _ _ => rfl
theorem posB_sub (D : Spots) : ∀ k ∈ posB D, k ∈ posS D := by
  intro k hk
  simp only [posB, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> simp [posS]

theorem Same.sub {l l' : List Nat} {a b : Machine} (h : Same l a b) (hs : ∀ k ∈ l', k ∈ l) : Same l' a b := fun k hk => h k (hs k hk)

theorem posS_sub (D : Spots) : ∀ k ∈ posS D, k ∈ posW D := by
  intro k hk
  simp only [posS, List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [posW, ClampSide.W0]
  rcases hk with rfl | rfl | rfl | rfl <;> simp

/-- the push's entry `a` after the end of the move `q0`: the position and the speed of `q0`, `Good`, and the return address outside the push -/
def Entry (m0 : Machine) (D : Spots) (T : Nat → Machine) (q0 a : Nat) : Prop :=
  (T a).pc = D.ip ∧ Same (posS D) (T a) (T q0) ∧ FrameModel.Good (FrameModel.Rom.of m0) (T a) ∧ inB D (ImpedePosition.returnPc (T a)) = false

/-- the facts of a phase, at the machine `T j`, after the end of the move `q0` -/
def PhiL (m0 : Machine) (D : Spots) (T : Nat → Machine) (j q0 : Nat) (l : List Nat) : Prop :=
  (l = [1] ∧ Same (posW D) (T j) (T q0)) ∨
  (l.head? = some 7 ∧ l.length = 3 ∧ Same (posS D) (T j) (T q0)) ∨
  (l = [9] ∧ ∃ c, q0 < c ∧ c < j ∧ (T c).pc = D.chk ∧ Same (posW D) (T c) (T q0) ∧ ClampSide.selM (FrameModel.Rom.of m0) D.cl (T c) ≠ none ∧
     selV (FrameModel.Rom.of m0) D.cl ((T c).ram.get! D.cl.x) ((T c).ram.get! D.cl.page) D.e0 D.e1 D.p0 D.p1 ≠ none) ∨
  (l = [5, 5] ∧ Same (posS D) (T j) (T q0)) ∨
  (l = [2, 2] ∧ ∃ a, q0 < a ∧ a < j ∧ Entry m0 D T q0 a ∧ ∀ j', a < j' → j' < j → inB D (T j').pc = true) ∨
  (l = [3, 3] ∧ ∃ a b', q0 < a ∧ a < b' ∧ b' ≤ j ∧ Entry m0 D T q0 a ∧ (∀ j', a < j' → j' < b' → inB D (T j').pc = true) ∧ inB D (T b').pc = false ∧
     ∀ j', b' ≤ j' → j' ≤ j → Same (posB D) (T j') (T b')) ∨
  (l = [6, 6] ∧ Same (posB D) (T j) (T q0))

/-- the fact of the walk: before the end of the move, no machine is at it; after, the first machine at it and the facts of the phase -/
def Phi (m0 : Machine) (D : Spots) (T : Nat → Machine) (j : Nat) (b : Bool) (l : List Nat) : Prop :=
  match b with
  | false => l = [] ∧ ∀ j', j' < j → (T j').pc ≠ D.q
  | true => ∃ q0, q0 < j ∧ (T q0).pc = D.q ∧ (∀ j', j' < q0 → (T j').pc ≠ D.q) ∧ PhiL m0 D T j q0 l

/-! ## One step of the fact -/

section
variable {E : Env} {F : Nat × UInt8}

/-- a state with a byte made more precise, with the machine's value, covers the machine -/
theorem sim_setK_mem {A : AS} {m : Machine} (hs : Sim E F A m) {d : Nat} {v : AB} (hv : v.mem (m.ram.get! d)) : Sim E F (A.setK d v) m := by
  refine { hs with ram := ?_, szR := ?_, szK := ?_ }
  · intro i hi
    show AB.mem ⟨(A.ram.set! d v.v).get! i, (A.kn.set! d v.k).get! i⟩ (m.ram.get! i)
    by_cases hdi : d = i
    · subst hdi
      rw [PipeTransitionAll.ba_get_set_self _ _ _ (by rw [hs.szR]; exact hi), PipeTransitionAll.ba_get_set_self _ _ _ (by rw [hs.szK]; exact hi)]
      exact hv
    · rw [PipeTransitionAll.ba_get_set_ne _ _ _ _ hdi, PipeTransitionAll.ba_get_set_ne _ _ _ _ hdi]
      exact hs.ram i hi
  · show (A.ram.set! d _).size = 2048
    rw [PipeTransitionAll.ba_size_set]
    exact hs.szR
  · show (A.kn.set! d _).size = 2048
    rw [PipeTransitionAll.ba_size_set]
    exact hs.szK

/-- with the counter not followed, the list is free -/
theorem sim_log {A : AS} {m : Machine} (hs : Sim E F A m) (hr : A.rk = false) (l : List Nat) : Sim E F { A with log := l } m :=
  { hs with rkv := fun h => absurd h (by simp [hr]) }

/-- with the counter not followed, the bit and the list are free -/
theorem sim_spent_log {A : AS} {m : Machine} (hs : Sim E F A m) (hr : A.rk = false) (l : List Nat) : Sim E F { A with spent := true, log := l } m :=
  { hs with rkv := fun h => absurd h (by simp [hr]) }

/-- **a piece that meets `keepL` keeps the bytes of `l`** over the step of the machine it covers, when they are not in the block buffers -/
theorem keep_same {P : Places} {l : List Nat} {A : AS} {m : Machine} (hO : PlacesOK E P) (hap : ∀ k ∈ l, k < P.bufLo ∨ P.bufLo + P.bufN ≤ k)
    (hs : Sim E F A m) (hh : SiteOK P m) (hk : keepL E P l A = true) : Same l (go step m).2 m := by
  intro k hk'
  unfold keepL at hk
  cases hc : (A.pc == P.erase && !A.nmi) with
  | true =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    exact erase_keep hO hs hc.2 hc.1 hh (hap k hk')
  | false =>
    rw [hc, Bool.false_or] at hk
    exact StepWrites.keep_step hs hk k (by simpa using hk')

theorem apart_of {D : Spots} {P : Places} (hap : apartP D P = true) {l : List Nat} (hl : ∀ k ∈ l, k ∈ posW D) :
    ∀ k ∈ l, k < P.bufLo ∨ P.bufLo + P.bufN ≤ k := by
  intro k hk
  have h := List.all_eq_true.1 hap k (hl k hk)
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using h

/-- **at the push's entry** `entryOK` gives `Good` and the return address outside the push -/
theorem entry_of {m0 : Machine} {D : Spots} {A : AS} {m : Machine} (hs : Sim E F A m) (hp : m.prg = m0.prg ∧ m.prgMask = m0.prgMask) (h : entryOK D A = true) :
    FrameModel.Good (FrameModel.Rom.of m0) m ∧ inB D (ImpedePosition.returnPc m) = false := by
  simp only [entryOK, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨hn, hk⟩, hv⟩, hr⟩ := h
  refine ⟨⟨hp.1, hp.2, hs.nmi.trans hn, hs.halted, hs.trk, hs.size, PositionWriters.and80 hs.ppuCtrl hk hv⟩, ?_⟩
  simp only [PositionWriters.retOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
  obtain ⟨⟨k1, k2⟩, k3⟩ := hr
  have m1 := hs.ram (FrameModel.stkI (A.s + 1)) (PositionWriters.stkI_lt0 _)
  have m2 := hs.ram (FrameModel.stkI (A.s + 1 + 1)) (PositionWriters.stkI_lt0 _)
  have e1 : m.ram.get! (FrameModel.stkI (A.s + 1)) = (A.getK (FrameModel.stkI (A.s + 1))).v := isK_eq (by simp [AB.isK, k1]) m1
  have e2 : m.ram.get! (FrameModel.stkI (A.s + 1 + 1)) = (A.getK (FrameModel.stkI (A.s + 1 + 1))).v := isK_eq (by simp [AB.isK, k2]) m2
  unfold ImpedePosition.returnPc
  rw [hs.s, e1, e2]
  exact k3

end

theorem ne_one_of_len {l : List Nat} (h : l.length = 3) : l ≠ [1] := by
  intro e; rw [e] at h; simp at h
theorem ne_of_len {l l' : List Nat} (h : l.length = 3) (h' : l'.length ≠ 3) : l ≠ l' := by
  intro e; rw [e] at h; exact h' h

/-- the pair of a machine is among the pairs where the clamp chooses nothing, when it chooses nothing there and the state knows the edges -/
theorem mem_quiet {E : FrameModel.Rom} {C : ClampSide.Places} {A : AS} {m : Machine} {F' : Nat × UInt8} {En : Env} (hs : Sim En F' A m) (hk : edgesK C A = true)
    (hsel : ClampSide.selM E C m = none) : (m.ram.get! C.page, m.ram.get! C.x) ∈ quiet E C A := by
  simp only [edgesK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  have e1 := isK_eq k1 (hs.ram _ (FrameModel.I_lt _))
  have e2 := isK_eq k2 (hs.ram _ (FrameModel.I_lt _))
  have e3 := isK_eq k3 (hs.ram _ (FrameModel.I_lt _))
  have e4 := isK_eq k4 (hs.ram _ (FrameModel.I_lt _))
  rw [selM_selV, e1, e2, e3, e4] at hsel
  unfold quiet
  refine List.mem_flatMap.2 ⟨(m.ram.get! C.page).toNat, List.mem_range.2 (UInt8.toNat_lt _), List.mem_filterMap.2 ⟨(m.ram.get! C.x).toNat,
    List.mem_range.2 (UInt8.toNat_lt _), ?_⟩⟩
  simp only [Nat.toUInt8, UInt8.ofNat_toNat, hsel, beq_self_eq_true, if_true]

/-- (round 39) when the state knows the edges and they are the room's, the clamp's choice on the machine is its choice for his pixel and page with the room's edges -/
theorem selM_ref {E : FrameModel.Rom} {D : Spots} {A : AS} {m : Machine} {F' : Nat × UInt8} {En : Env} (hs : Sim En F' A m) (hk : edgesK D.cl A = true)
    (hR : edgesR D A = true) :
    ClampSide.selM E D.cl m = selV E D.cl (m.ram.get! D.cl.x) (m.ram.get! D.cl.page) D.e0 D.e1 D.p0 D.p1 := by
  simp only [edgesK, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
  simp only [edgesR, Bool.and_eq_true, beq_iff_eq] at hR
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hR
  have e1 := isK_eq k1 (hs.ram _ (FrameModel.I_lt _))
  have e2 := isK_eq k2 (hs.ram _ (FrameModel.I_lt _))
  have e3 := isK_eq k3 (hs.ram _ (FrameModel.I_lt _))
  have e4 := isK_eq k4 (hs.ram _ (FrameModel.I_lt _))
  rw [selM_selV, e1, e2, e3, e4, r1, r2, r3, r4]

/-! ## What `okP` asks, phase by phase -/

section
variable {E : Env} {P : Places} {D : Spots} {A : AS}

theorem ok_one (hs : A.spent = true) (hl : A.log = [1]) (h : okP E P D A = true) : A.pc ≠ D.sret ∧ keepL E P (posW D) A = true := by
  simp [okP, hs, hl] at h
  exact h
theorem ok_seven (hs : A.spent = true) (hl1 : A.log.head? = some 7) (hl2 : A.log.length = 3) (h : okP E P D A = true) : keepL E P (posS D) A = true := by
  simp [okP, hs, ne_one_of_len hl2, hl1, hl2] at h
  exact h
theorem ok_five (hs : A.spent = true) (hl : A.log = [5, 5]) (h : okP E P D A = true) : inB D A.pc = false ∧ keepL E P (posS D) A = true := by
  simp [okP, hs, hl] at h
  exact h
theorem ok_two (hs : A.spent = true) (hl : A.log = [2, 2]) (hp : A.pc = D.ip) (h : okP E P D A = true) : entryOK D A = true := by
  simp [okP, hs, hl, hp] at h
  exact h
theorem ok_three (hs : A.spent = true) (hl : A.log = [3, 3]) (h : okP E P D A = true) : inB D A.pc = false ∧ keepL E P (posB D) A = true := by
  simp [okP, hs, hl] at h
  exact h
theorem ok_six (hs : A.spent = true) (hl : A.log = [6, 6]) (h : okP E P D A = true) : inB D A.pc = false ∧ keepL E P (posB D) A = true := by
  simp [okP, hs, hl] at h
  exact h
theorem ok_eight (hs : A.spent = true) (hl : A.log = [8]) (h : okP E P D A = true) : False := by
  simp [okP, hs, hl] at h

end

theorem phi_of {m0 : Machine} {D : Spots} {T : Nat → Machine} {j : Nat} {b : Bool} {l : List Nat} (hb : b = true)
    (h : ∃ q0, q0 < j ∧ (T q0).pc = D.q ∧ (∀ j', j' < q0 → (T j').pc ≠ D.q) ∧ PhiL m0 D T j q0 l) : Phi m0 D T j b l := by
  subst hb; exact h

section
variable {sy : Syms} {m0 : Machine} {E : Env} {F : Nat × UInt8} {P : Places}

/-- **The step of the fact**: at each instruction of the frame a piece of the zone covers the machine, and if it meets `okP` the fact holds at the next instruction -/
theorem phi_step (hO : PlacesOK E P) (hap : apartP (spotsOf sy m0) P = true) {m : Machine} {i : UInt8} (hk : ∀ j, SiteOK P (trace m i j))
    (hprg : m.prg = m0.prg ∧ m.prgMask = m0.prgMask) (j : Nat) (A' : AS)
    (hΦ : Phi m0 (spotsOf sy m0) (trace m i) j A'.spent A'.log) (hs : Sim E F A' (trace m i j)) (hf : (trace m i j).frame = m.frame) (hr : A'.rk = false) :
    ∃ A₁ ∈ zoneP (FrameModel.Rom.of m0) E P (spotsOf sy m0) A', Sim E F A₁ (trace m i j) ∧
      (okP E P (spotsOf sy m0) A₁ = true → Phi m0 (spotsOf sy m0) (trace m i) (j + 1) A₁.spent A₁.log) := by
  have hstep : trace m i (j + 1) = (go step (trace m i j)).2 := trace_succ hf hs.halted
  have keepS : ∀ {A₁ : AS} {l : List Nat}, Sim E F A₁ (trace m i j) → keepL E P l A₁ = true → (∀ k ∈ l, k ∈ posW (spotsOf sy m0)) →
      Same l (trace m i (j + 1)) (trace m i j) := by
    intro A₁ l h1 h2 h3
    rw [hstep]
    exact keep_same hO (apart_of hap h3) h1 (hk j) h2
  have hW : ∀ k ∈ posW (spotsOf sy m0), k ∈ posW (spotsOf sy m0) := fun _ h => h
  have hSW := posS_sub (spotsOf sy m0)
  have hBW : ∀ k ∈ posB (spotsOf sy m0), k ∈ posW (spotsOf sy m0) := fun k h => hSW k (posB_sub _ k h)
  cases hsp : A'.spent with
  | false =>
    simp only [Phi, hsp] at hΦ
    obtain ⟨hl, hno⟩ := hΦ
    by_cases hq : A'.pc = (spotsOf sy m0).q
    · refine ⟨{ A' with spent := true, log := [1] }, ?_, sim_spent_log hs hr [1], fun hok => ?_⟩
      · simp [zoneP, hsp, hq, hl]
      · have hk' := (ok_one (A := { A' with spent := true, log := [1] }) rfl rfl hok).2
        exact phi_of rfl ⟨j, Nat.lt_succ_self j, by rw [hs.pc]; exact hq, hno, Or.inl ⟨rfl, keepS (sim_spent_log hs hr [1]) hk' hW⟩⟩
    · refine ⟨A', ?_, hs, fun _ => ?_⟩
      · simp [zoneP, hsp, hq]
      · simp only [Phi, hsp]
        refine ⟨hl, fun j' hj' => ?_⟩
        rcases Nat.lt_or_ge j' j with h | h
        · exact hno j' h
        · rw [show j' = j by omega, hs.pc]; exact hq
  | true =>
    simp only [Phi, hsp] at hΦ
    obtain ⟨q0, hq0, hpq, hfirst, hL⟩ := hΦ
    rcases hL with ⟨hl, hS⟩ | ⟨hl1, hl2, hS⟩ | ⟨hl, c, hc1, hc2, hc3, hc4, hc5, hc6⟩ | ⟨hl, hS⟩ | ⟨hl, a, ha1, ha2, hEn, hin⟩ |
      ⟨hl, a, b', ha1, ha2, hb, hEn, hin, hout, hsame⟩ | ⟨hl, hS⟩
    · -- after the end of the move, before the routine of the offscreen bits
      by_cases hc : A'.pc = (spotsOf sy m0).chk
      · have hz : zoneP (FrameModel.Rom.of m0) E P (spotsOf sy m0) A' = split (FrameModel.Rom.of m0) (spotsOf sy m0) A' := by simp [zoneP, hsp, hl, hc]
        cases he : (edgesK (spotsOf sy m0).cl A' && edgesR (spotsOf sy m0) A') with
        | false =>
          refine ⟨{ A' with log := [8] }, ?_, sim_log hs hr [8], fun hok => ?_⟩
          · rw [hz]; simp [split, he]
          · exact (ok_eight (A := { A' with log := [8] }) hsp rfl hok).elim
        | true =>
          have he2 : edgesK (spotsOf sy m0).cl A' = true ∧ edgesR (spotsOf sy m0) A' = true := by simpa using he
          by_cases hsel : ClampSide.selM (FrameModel.Rom.of m0) (spotsOf sy m0).cl (trace m i j) = none
          · let pg := (trace m i j).ram.get! (spotsOf sy m0).cl.page
            let x := (trace m i j).ram.get! (spotsOf sy m0).cl.x
            have hsA : Sim E F (pieceOf (spotsOf sy m0) A' pg x) (trace m i j) :=
              sim_log (sim_setK_mem (sim_setK_mem hs (mem_known_self x)) (mem_known_self pg)) hr _
            refine ⟨pieceOf (spotsOf sy m0) A' pg x, ?_, hsA, fun hok => ?_⟩
            · rw [hz]
              simp only [split, he, if_true]
              exact List.mem_append_left _ (List.mem_map.2 ⟨(pg, x), mem_quiet hs he2.1 hsel, rfl⟩)
            · have hk' := ok_seven (A := pieceOf (spotsOf sy m0) A' pg x) hsp rfl rfl hok
              exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inl ⟨rfl, rfl, (keepS hsA hk' hSW).trans (hS.sub hSW)⟩)⟩
          · refine ⟨{ A' with log := [9] }, ?_, sim_log hs hr [9], fun _ => ?_⟩
            · rw [hz]
              simp only [split, he, if_true]
              exact List.mem_append_right _ (List.mem_singleton.2 rfl)
            · have hselV := hsel
              rw [selM_ref (E := FrameModel.Rom.of m0) hs he2.1 he2.2] at hselV
              exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inl ⟨rfl, j, hq0, Nat.lt_succ_self j, by rw [hs.pc]; exact hc, hS, hsel, hselV⟩))⟩
      · refine ⟨A', by simp [zoneP, hsp, hl, hc], hs, fun hok => ?_⟩
        have hk' := (ok_one hsp hl hok).2
        exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inl ⟨hl, (keepS hs hk' hW).trans hS⟩⟩
    · -- the pieces with the pixel and the page known
      have h1 : A'.log ≠ [1] := ne_one_of_len hl2
      by_cases hr' : A'.pc = (spotsOf sy m0).sret
      · refine ⟨{ A' with log := [5, 5] }, by simp [zoneP, hsp, h1, hl1, hl2, hr'], sim_log hs hr _, fun hok => ?_⟩
        have hk' := (ok_five (A := { A' with log := [5, 5] }) hsp rfl hok).2
        exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (keepS (sim_log hs hr _) hk' hSW).trans hS⟩)))⟩
      · refine ⟨A', by simp [zoneP, hsp, h1, hl1, hl2, hr'], hs, fun hok => ?_⟩
        have hk' := ok_seven hsp hl1 hl2 hok
        exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inl ⟨hl1, hl2, (keepS hs hk' hSW).trans hS⟩)⟩
    · -- the rest of the clamp's choices
      refine ⟨A', by simp [zoneP, hsp, hl], hs, fun _ => ?_⟩
      exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inl ⟨hl, c, hc1, by omega, hc3, hc4, hc5, hc6⟩))⟩
    · -- after the scroll handler, before the push
      by_cases hp : A'.pc = (spotsOf sy m0).ip
      · refine ⟨{ A' with log := [2, 2] }, by simp [zoneP, hsp, hl, hp], sim_log hs hr _, fun hok => ?_⟩
        have he := ok_two (A := { A' with log := [2, 2] }) hsp rfl hp hok
        have hpj : (trace m i j).prg = m0.prg ∧ (trace m i j).prgMask = m0.prgMask := by
          obtain ⟨a1, a2⟩ := StepPrg.trace_prg m i j
          exact ⟨a1.trans hprg.1, a2.trans hprg.2⟩
        obtain ⟨g, hret⟩ := entry_of (sim_log hs hr _) hpj he
        exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, hq0, Nat.lt_succ_self j,
          ⟨by rw [hs.pc]; exact hp, hS, g, hret⟩, fun j' h1 h2 => absurd h2 (by omega)⟩))))⟩
      · cases hv : keepL E P [(spotsOf sy m0).cl.speed] A' with
        | true =>
          refine ⟨A', by simp [zoneP, hsp, hl, hp, hv], hs, fun hok => ?_⟩
          have hk' := (ok_five hsp hl hok).2
          exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, (keepS hs hk' hSW).trans hS⟩)))⟩
        | false =>
          refine ⟨{ A' with log := [6, 6] }, by simp [zoneP, hsp, hl, hp, hv], sim_log hs hr _, fun hok => ?_⟩
          have hk' := (ok_six (A := { A' with log := [6, 6] }) hsp rfl hok).2
          exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
            (keepS (sim_log hs hr _) hk' hBW).trans (hS.sub (posB_sub _))⟩)))))⟩
    · -- inside the push
      by_cases hb : inB (spotsOf sy m0) A'.pc = true
      · refine ⟨A', by simp [zoneP, hsp, hl, hb], hs, fun _ => ?_⟩
        refine phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, a, ha1, by omega, hEn, fun j' h1 h2 => ?_⟩))))⟩
        rcases Nat.lt_or_ge j' j with h | h
        · exact hin j' h1 h
        · rw [show j' = j by omega, hs.pc]; exact hb
      · have hb' : inB (spotsOf sy m0) A'.pc = false := by simpa using hb
        refine ⟨{ A' with log := [3, 3] }, by simp [zoneP, hsp, hl, hb'], sim_log hs hr _, fun hok => ?_⟩
        have hk' := (ok_three (A := { A' with log := [3, 3] }) hsp rfl hok).2
        refine phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a, j, ha1, ha2, by omega, hEn, hin,
          by rw [hs.pc]; exact hb', fun j' h1 h2 => ?_⟩)))))⟩
        rcases Nat.lt_or_ge j' (j + 1) with h | h
        · rw [show j' = j by omega]; exact Same.refl _ _
        · rw [show j' = j + 1 by omega]; exact keepS (sim_log hs hr _) hk' hBW
    · -- after the push
      refine ⟨A', by simp [zoneP, hsp, hl], hs, fun hok => ?_⟩
      have hk' := (ok_three hsp hl hok).2
      refine phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, a, b', ha1, ha2, by omega, hEn, hin, hout, fun j' h1 h2 => ?_⟩)))))⟩
      rcases Nat.lt_or_ge j' (j + 1) with h | h
      · exact hsame j' h1 (by omega)
      · rw [show j' = j + 1 by omega]; exact (keepS hs hk' hBW).trans (hsame j hb (Nat.le_refl _))
    · -- after a step that may write the speed, with no push before
      refine ⟨A', by simp [zoneP, hsp, hl], hs, fun hok => ?_⟩
      have hk' := (ok_six hsp hl hok).2
      exact phi_of hsp ⟨q0, by omega, hpq, hfirst, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, (keepS hs hk' hBW).trans hS⟩)))))⟩

end

/-! ## The frame -/

theorem posP_same {sy : Syms} {m0 : Machine} {M N : Machine} (h : Same (posB (spotsOf sy m0)) M N) : posP sy M = posP sy N := by
  have e1 := h _ (List.mem_cons_self ..)
  have e2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have f1 : peek M sy.Player_X_Position = peek N sy.Player_X_Position := e1
  have f2 : peek M sy.Player_PageLoc = peek N sy.Player_PageLoc := e2
  have f3 : peek M sy.SprObject_X_MoveForce = peek N sy.SprObject_X_MoveForce := e3
  unfold posP
  rw [f1, f2, f3]

theorem speed_same {sy : Syms} {m0 : Machine} {M N : Machine} (h : Same (posS (spotsOf sy m0)) M N) : peek M sy.Player_X_Speed = peek N sy.Player_X_Speed :=
  h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem selM_same {E : FrameModel.Rom} {C : ClampSide.Places} {M N : Machine} (h : Same (ClampSide.W0 C) M N) :
    ClampSide.selM E C M = ClampSide.selM E C N := by
  rw [ClampSide.selM_eq, ClampSide.selM_eq, ClampSide.xM_congr (E := E) (P := C) (y := 1) (by simp) h, ClampSide.xM_congr (E := E) (P := C) (y := 0) (by simp) h]

section
variable {sy : Syms} {m0 : Machine}

/-- **The frame from the end of the move.** The frame comes to the end of the move `PlayerSubs` at most once. If it comes there, and the clamp at the screen's edge
chooses nothing there (`ClampSide.selM`), it ends with the position there plus `256·d` modulo `2²⁴`, `d` = 0, −1, or 1 from a speed at most 0 there
(`RoomJoin.CollideM`). The frame starts in the room's condition, each instruction meets `SiteOK`, and each instruction away from the idle loop runs at least 64 dots before
the frame's end. -/
theorem after_QP {E : Env} {P : Places} {r : Machine} {K : List (Nat × UInt8)} {C : CfgS} {Fu : Nat}
    (h : OKV (phP (FrameModel.Rom.of m0) E P (spotsOf sy m0)) E P r K C Fu) (hfin : C.fin = finP (spotsOf sy m0)) (hap : apartP (spotsOf sy m0) P = true)
    (hi : ImpedePosition.check sy m0 = true) {idle : UInt16} (hidle : FrameModel.idleAt (FrameModel.Rom.of m0) idle = true)
    {m : Machine} {i : UInt8} (hm : RoomCond E r K m) (hk : ∀ j, SiteOK P (trace m i j)) (hprg : m.prg = m0.prg ∧ m.prgMask = m0.prgMask)
    (ht : ∀ j, (trace m i j).pc ≠ idle → (trace m i j).fdot ≤ dotsPerFrame - 64) :
    (∀ j j', (trace m i j).pc = sy.PlayerSubs → (trace m i j').pc = sy.PlayerSubs → j = j') ∧
    ∀ j, (trace m i j).pc = sy.PlayerSubs →
      (ClampSide.selM (FrameModel.Rom.of m0) (ClampSide.places sy m0) (trace m i j) = none ∨
        RoomJoin.selR sy m0 (peek (trace m i j) sy.Player_PageLoc) (peek (trace m i j) sy.Player_X_Position) = none) →
      RoomJoin.CollideM sy (trace m i j) (frame m i) := by
  obtain ⟨S, hw, hs, s1, s2, _⟩ := start_of_room h hm
  have hO : PlacesOK C.E C.P := by rw [h.env, h.pl]; exact h.places
  have hk' : ∀ j, SiteOK C.P (trace m i j) := by rw [h.pl]; exact hk
  have h0 : Phi m0 (spotsOf sy m0) (trace m i) 0 S.spent S.log := by
    rw [s1, s2]; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hall, J, hJ1, hJ2, hJ3, B, hB1, hB2, hB3⟩ := frame_of_walkC (Z := phP (FrameModel.Rom.of m0) E P (spotsOf sy m0))
    (Phi m0 (spotsOf sy m0) (trace m i)) hO h.table h.ops (by show 2 ≤ (2 : UInt8).toNat; decide) (by rw [h.env]; exact h.pad) hw hs hk' h0
    (fun j A' hΦ hs' hf hr => by
      have hs'' : Sim E (m.frame, 2) A' (trace m i j) := by rw [← h.env]; exact hs'
      obtain ⟨A₁, a1, a2, a3⟩ := phi_step h.places hap hk hprg j A' hΦ hs'' hf hr
      exact ⟨A₁, a1, by rw [h.env]; exact a2, a3⟩)
  have hfB : finP (spotsOf sy m0) B = true := by rw [← hfin]; exact hB1
  simp only [finP, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfB
  obtain ⟨hB22, hBq⟩ := hfB
  have hbefore : ∀ j, (trace m i j).pc = sy.PlayerSubs → j < J ∧ ∀ j', j' < j → (trace m i j').pc ≠ sy.PlayerSubs := by
    intro j hj
    have hjJ : j < J := by
      rcases Nat.lt_or_ge j J with h1 | h1
      · exact h1
      · exfalso
        have e := trace_stop (m := m) (i := i) (j := J) (by simp [hJ1]) (j - J)
        rw [show J + (j - J) = j by omega] at e
        rw [e, hB2.pc] at hj
        exact hBq hj
    refine ⟨hjJ, ?_⟩
    obtain ⟨A, hsA, hpre, hΦA⟩ := hall j (hJ2 j hjJ)
    cases hsp : A.spent with
    | true =>
      exfalso
      have hpre' : (!(A.pc == (spotsOf sy m0).q && A.spent)) = true := hpre
      rw [hsp] at hpre'
      have hne : A.pc ≠ (spotsOf sy m0).q := by simpa using hpre'
      exact hne (by rw [← hsA.pc]; exact hj)
    | false =>
      simp only [Phi, hsp] at hΦA
      exact hΦA.2
  have uniq : ∀ j j', (trace m i j).pc = sy.PlayerSubs → (trace m i j').pc = sy.PlayerSubs → j = j' := by
    intro j j' h1 h2
    rcases Nat.lt_trichotomy j j' with e | e | e
    · exact absurd h1 ((hbefore j' h2).2 j e)
    · exact e
    · exact absurd h2 ((hbefore j h1).2 j' e)
  refine ⟨uniq, fun jq hq hsel => ?_⟩
  have hjqJ := (hbefore jq hq).1
  cases hsB : B.spent with
  | false =>
    simp only [Phi, hsB] at hB3
    exact absurd hq (hB3.2 jq hjqJ)
  | true =>
    simp only [Phi, hsB] at hB3
    obtain ⟨q0, _, hpq, _, hL⟩ := hB3
    have e0 : jq = q0 := uniq jq q0 hq hpq
    subst e0
    rw [hJ3]
    have zero : posP sy (trace m i J) = posP sy (trace m i jq) → RoomJoin.CollideM sy (trace m i jq) (trace m i J) := fun e => ⟨0, Or.inl rfl, by rw [e]; simp⟩
    rcases hL with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, c, _, _, _, hc4, hc5, hc6⟩ | ⟨_, hS⟩ | ⟨hl, _⟩ |
      ⟨_, a, b', _, ha2, hb, ⟨hpa, hSa, hga, hra⟩, hin, _, hsame⟩ | ⟨_, hS⟩
    · exact zero (posP_same (hS.sub (fun k h => posS_sub _ k (posB_sub _ k h))))
    · exact zero (posP_same (hS.sub (posB_sub _)))
    · rcases hsel with hsel | hsel
      · exact absurd ((selM_same hc4).trans hsel) hc5
      · -- the pixel and the page at the routine of the offscreen bits are those of the end of the move
        have ex : (trace m i c).ram.get! (spotsOf sy m0).cl.x = peek (trace m i jq) sy.Player_X_Position := hc4 _ (by simp [posW, ClampSide.W0])
        have ep : (trace m i c).ram.get! (spotsOf sy m0).cl.page = peek (trace m i jq) sy.Player_PageLoc := hc4 _ (by simp [posW, ClampSide.W0])
        rw [ex, ep] at hc6
        exact absurd hsel hc6
    · exact zero (posP_same (hS.sub (posB_sub _)))
    · exact absurd hl hB22
    · -- the push: `ImpedePosition.routine_return` from its entry `a`; its return comes at or after the first instruction outside it (`b'`)
      have hpI : (trace m i a).pc = sy.ImpedePlayerMove := hpa
      obtain ⟨k, _, _, pcR, sR, _, _, _, hm', ifr⟩ := ImpedePosition.routine_return hi hga hpI
      have hfa : (trace m i a).frame = m.frame := hJ2 a (by omega)
      have eq := FrameModel.trace_inFrame hidle hfa ifr ht k (Nat.le_refl k)
      have kp := PositionKeep.pos_of_stack sR
      have hlt : a + k < J := PositionDispatch.before_end hJ1 eq.2
      have hout' : inB (spotsOf sy m0) (trace m i (a + k)).pc = false := by rw [eq.1, pcR]; exact hra
      have hb'le : b' ≤ a + k := by
        rcases Nat.lt_or_ge (a + k) b' with h1 | h1
        · have h2 := hin (a + k) (by omega) h1
          rw [hout'] at h2
          cases h2
        · exact h1
      have sa := hsame (a + k) hb'le (by omega)
      have sJ := hsame J (by omega) (Nat.le_refl _)
      have hPJ : posP sy (trace m i J) = posP sy (trace m i (a + k)) := posP_same (sJ.trans sa.symm)
      have hPa : posP sy (trace m i a) = posP sy (trace m i jq) := posP_same (hSa.sub (posB_sub _))
      have hva : peek (trace m i a) sy.Player_X_Speed = peek (trace m i jq) sy.Player_X_Speed := speed_same hSa
      rw [← eq.1] at hm'
      have hd := ImpedePosition.delta_bounds ((trace m i a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace m i a) sy.Player_X_Speed)
      refine ⟨ImpedePosition.delta ((trace m i a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace m i a) sy.Player_X_Speed), ?_, ?_⟩
      · rcases (show ImpedePosition.delta ((trace m i a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace m i a) sy.Player_X_Speed) = 0 ∨
            ImpedePosition.delta ((trace m i a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace m i a) sy.Player_X_Speed) = -1 ∨
            ImpedePosition.delta ((trace m i a).ram.get! (ImpedePosition.sites sy m0).side) (peek (trace m i a) sy.Player_X_Speed) = 1 by omega) with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · refine Or.inr (Or.inr ⟨e, ?_⟩)
          rw [← hva]
          exact ImpedePosition.positive_only (side := (trace m i a).ram.get! (ImpedePosition.sites sy m0).side) (by omega)
      · rw [hPJ, ← hPa]; exact hm'
    · exact zero (posP_same hS)

end

section
open ScreenPage (placesR envR refR aidsOf)

/-- **A frame of the room that comes to the end of the move, where the clamp at the screen's edge chooses nothing, ends with the position there, or one pixel back,
or one pixel forward from a speed at most 0 there, modulo `2²⁴`** (`RoomJoin.CollideM`), and comes to the end of the move once. `after_QP` on the room's walk `checkP`. -/
theorem push_frame {sy : Syms} {nm : Names} {m0 : Machine} (hcp : checkP sy nm m0 = true) (hap : apartP (spotsOf sy m0) (placesR sy nm m0) = true)
    (hi : ImpedePosition.check sy m0 = true) {idle : UInt16} (hidle : FrameModel.idleAt (FrameModel.Rom.of m0) idle = true)
    {m : Machine} {input : UInt8} (hm : RoomCond (envR sy nm m0) (refR m0) (RoomMap.knownT sy nm m0) m)
    (sites : ∀ j, SiteOK (placesR sy nm m0) (trace m input j)) (hprg : m.prg = m0.prg ∧ m.prgMask = m0.prgMask)
    (ht : ∀ j, (trace m input j).pc ≠ idle → (trace m input j).fdot ≤ dotsPerFrame - 64) :
    (∀ j j', (trace m input j).pc = sy.PlayerSubs → (trace m input j').pc = sy.PlayerSubs → j = j') ∧
    ∀ j, (trace m input j).pc = sy.PlayerSubs →
      (ClampSide.selM (FrameModel.Rom.of m0) (ClampSide.places sy m0) (trace m input j) = none ∨
        RoomJoin.selR sy m0 (peek (trace m input j) sy.Player_PageLoc) (peek (trace m input j) sy.Player_X_Position) = none) →
      RoomJoin.CollideM sy (trace m input j) (frame m input) :=
  after_QP (RoomVert.okV_of_check hcp) RoomVert.cfgOfV_fin hap hi hidle hm sites hprg ht

end

end Smbrta.RoomPush
