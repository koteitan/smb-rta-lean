import Theorems.AreaCastle

/-!
# Above ground: the area parser's pointer and offsets across frames, and the castle's start row on every frame

Round 38 (`AreaCastle`) proved the castle's start row on a frame whose area parser, after the scroll handler's call, reads through the area data's pointer
of the machine at control and loads only even offsets (`AreaCastle.Good`); the field `OnFrames.castleRow` was asked on the other frames. Here a frame
keeps these facts from its start to its end, so they hold on every frame from control on, and the field is gone.

The invariant on one state is `Inv`: the area data's pointer has its value at control, and the area data's offset and the three objects' offsets are even.
No bound is needed: the parser adds 2 to the area data's offset (modulo 256) and copies it into an object's offset, so evenness is kept. On every even
offset the area's data gives a castle object a start row of at most 10, so the walk needs no bound either.

A frame that starts with `Inv` keeps it (`frame_inv`):
* from its start to the first arrival at the player's routine, and on a frame that does not come there (a paused frame), the walks of `CtrlKeep` follow
  each of the six bytes (no store before the arrival has a target that the walk does not know: `keep_cutI`, `keep_noCutI`);
* from the arrival to the scroll handler's call, the walks of `PlaceKeep` follow each byte (`keep_subsI`); for the two bytes of the pointer the walk
  needs the jumpspring's byte known to be 0 at the arrival (the player's move routine takes its index from it), which the frames above ground have
  (`SurfaceFrames.CtlState`);
* from the scroll handler's call to the frame's end, a walk like that of `AreaCastle` (`walkC`) with the pointer known and protected (the one-instruction
  condition `MissA`: no store through an index or a pointer writes it), the offsets known even, the block buffer's column and the block objects' offset
  of `SideAcross.FactsAt`, and the staircase's read of its row table inside the table (`StairIn`, the condition of part f's field
  `PoleJoin.Run.stairRow`); it splits the offsets into their even values at each load and at the parser's increments (by their known bits: no
  condition), forgets them back to "even" where states join, splits bit 7 of an object's length, and checks the castle's start row at the loop's head
  (`AreaCastle.okC`) and `Inv` at the frame's end (`finI`).

The searches that make the tables are no part of the proof; the check is `check`. There is no game data in this file: the bytes are symbols or found in
the program (`AreaCastle.placesOf`), and the pointer's value is that of the machine at control. Page: `1-1/e-2-10-3-29-AreaInv.md`.
-/

namespace Smbrta.AreaInv

open TaintRun
open PipeTransitionAll (go)
open AfterKeep (walkQ1)
open AreaCastle (CP)

variable {sy : Syms}

/-! ## The bytes, the invariant, and the conditions on one instruction -/

/-- the area data's offset and the three objects' offsets, as RAM indices -/
def offs (P : CP) : List Nat := [P.ado, P.aob, P.aob + 1, P.aob + 2]

/-- the two bytes of the area data's pointer, as RAM indices -/
def ptrI (P : CP) : List Nat := [P.apZ.toNat, (P.apZ + 1).toNat]

/-- the six bytes of the invariant -/
def bytes (P : CP) : List Nat := ptrI P ++ offs P

/-- **The invariant on one state**: the area data's pointer has the value `P.pv` (that of the machine at control), and the four offsets are even -/
def Inv (P : CP) (m : Machine) : Prop :=
  m.ram.get! P.apZ.toNat = P.pv.toUInt8 ∧ m.ram.get! (P.apZ + 1).toNat = (P.pv >>> 8).toUInt8 ∧ ∀ d ∈ offs P, m.ram.get! d &&& 1 = 0

/-- `Inv`, for a program -/
def invB (P : CP) (m : Machine) : Bool :=
  m.ram.get! P.apZ.toNat == P.pv.toUInt8 && m.ram.get! (P.apZ + 1).toNat == (P.pv >>> 8).toUInt8 && (offs P).all fun d => m.ram.get! d &&& 1 == 0

theorem inv_of_B {P : CP} {m : Machine} (h : invB P m = true) : Inv P m := by
  simp only [invB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `Inv` depends only on the six bytes -/
theorem inv_of_eq {P : CP} {m m' : Machine} (h : Inv P m) (he : ∀ d ∈ bytes P, m'.ram.get! d = m.ram.get! d) : Inv P m' := by
  refine ⟨?_, ?_, fun d hd => ?_⟩
  · rw [he _ (by simp [bytes, ptrI])]; exact h.1
  · rw [he _ (by simp [bytes, ptrI])]; exact h.2.1
  · rw [he d (List.mem_append_right _ hd)]; exact h.2.2 d hd

/-- **At one instruction**: a store through an index or a pointer writes neither byte of the area data's pointer -/
def MissA (P : CP) (m : Machine) : Prop := PushTimer.SideWL (ptrI P) m

/-- `MissA`, for a program -/
def missAB (P : CP) (m : Machine) : Bool :=
  match PipeWrites.wTarget (PipeWrites.opAt m) m with
  | some t => !(decide (t < 0x2000) && (ptrI P).contains (t &&& 0x7FF).toNat)
  | none => true

/-- the staircase's read of its row table: the first `LDX abs,Y` of the staircase object (as `PoleStair.rd`) -/
def stairRd (sy : Syms) (m0 : Machine) : UInt16 := PipeEntryRule.findOp m0 sy.StaircaseObject 0xBE 32

/-- the staircase's counter's start value: the operand of the first `LDA #` of the staircase object (as `PoleStair.top`) -/
def stairTop (sy : Syms) (m0 : Machine) : Nat := (romByte m0 (PipeEntryRule.findOp m0 sy.StaircaseObject 0xA9 32 + 1)).toNat

/-- **At one instruction**: at the staircase's read of its row table the index `Y` is below the counter's start value (the condition of part f's field
`PoleJoin.Run.stairRow`, `PoleStair.StairRow`) -/
def StairIn (sy : Syms) (m0 : Machine) (m : Machine) : Prop := m.pc = stairRd sy m0 → m.y.toNat < stairTop sy m0

/-! ## The split of the walk -/

/-- a byte known even stays known even, and nothing else of it is known -/
def evenB (b : AB) : AB := if b.k &&& 1 == 1 && b.v &&& 1 == 0 then ⟨0, 1⟩ else AB.top

theorem low_of_mem {b : AB} {x : UInt8} (h : b.mem x) (h1 : b.k &&& 1 = 1) (h0 : b.v &&& 1 = 0) : x &&& 1 = 0 := by
  have h' : x &&& b.k = b.v &&& b.k := h
  calc x &&& 1 = x &&& (b.k &&& 1) := by rw [h1]
    _ = (x &&& b.k) &&& 1 := by rw [UInt8.and_assoc]
    _ = (b.v &&& b.k) &&& 1 := by rw [h']
    _ = b.v &&& (b.k &&& 1) := by rw [UInt8.and_assoc]
    _ = b.v &&& 1 := by rw [h1]
    _ = 0 := h0

theorem mem_evenB {b : AB} {x : UInt8} (h : b.mem x) : (evenB b).mem x := by
  unfold evenB
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    show x &&& 1 = 0 &&& 1
    rw [low_of_mem h hc.1 hc.2]
    rfl
  · exact mem_top x

/-- the state with the four offsets known even if they were, and nothing else known of them -/
def forgetE (P : CP) (A : AS) : AS := (offs P).foldl (fun A d => A.setK d (evenB (A.getK d))) A

theorem sim_forgetL {E : Env} {F : Nat × UInt8} {m : Machine} : ∀ (l : List Nat) (A : AS), Sim E F A m → (∀ d ∈ l, d < 2048) →
    Sim E F (l.foldl (fun A d => A.setK d (evenB (A.getK d))) A) m
  | [], _, hs, _ => hs
  | d :: t, A, hs, hl => by
    simp only [List.foldl_cons]
    exact sim_forgetL t _ (SideRange.sim_setK_same hs (mem_evenB (hs.ram d (hl d List.mem_cons_self)))) (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem sim_forgetE {E : Env} {F : Nat × UInt8} {P : CP} {A : AS} {m : Machine} (hs : Sim E F A m) (hd : ∀ d ∈ offs P, d < 2048) :
    Sim E F (forgetE P A) m :=
  sim_forgetL _ _ hs hd

/-- the same, with `Y` not known -/
def forgetEO (P : CP) (A : AS) : AS := forgetE P { A with y := AB.top }

/-- at the staircase's read, `Y` into its values below the counter's start value (by `StairIn`); elsewhere `SideLoop.spL` (as `PoleStair.spS`) -/
def spSt (sy : Syms) (m0 : Machine) (E : Env) (A : AS) : List AS :=
  if A.pc == stairRd sy m0 then (SideRange.valsIn A.y 0 (stairTop sy m0 - 1)).map fun v => { A with y := AB.known v } else SideLoop.spL sy E A

theorem cov_spSt {m0 : Machine} {E : Env} {F : Nat × UInt8} : SideAcross.CovH E F (StairIn sy m0) (spSt sy m0 E) := by
  intro A m hH hs
  unfold spSt
  split
  · rename_i hc
    have hp : m.pc = stairRd sy m0 := by rw [hs.pc]; exact beq_iff_eq.1 hc
    have hy : m.y.toNat < stairTop sy m0 := hH hp
    exact ⟨{ A with y := AB.known m.y }, List.mem_map.2 ⟨m.y, SideRange.mem_valsIn hs.y (Nat.zero_le _) (by omega), rfl⟩,
      { hs with y := TaintRun.mem_known_self _ }, rfl⟩
  · exact SideLoop.cov_spL sy A m hs

/-- the operand byte of the instruction at the machine's `pc` -/
def opnd1 (m : Machine) : UInt8 := m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat

/-- the target of a store `zp,X` (as `PoleTileKeep.zpx_eq`) -/
theorem zpx_eq {m : Machine} (hp : m.pc + 1 ≥ 0x8000) : (go mZpx { m with pc := m.pc + 1 }).1 = (opnd1 m + m.x).toUInt16 := by
  have e : go mZpx { m with pc := m.pc + 1 } = go (fetch >>= fun b => get >>= fun s => pure (b + s.x).toUInt16) { m with pc := m.pc + 1 } := rfl
  rw [e, PipeTransitionAll.go_bind, TaintRun.fetch_rom (m := { m with pc := m.pc + 1 }) hp]
  rfl

/-- the index is known and the store's target is a byte of the pointer: a piece that `MissA` excludes -/
def hitsPtr (P : CP) (E : Env) (A : AS) : Bool :=
  let op := SideRange.opA E A
  let hit := fun (t : UInt16) => decide (t < 0x2000) && (ptrI P).contains (t &&& 0x7FF).toNat
  decide (0x8000 ≤ A.pc + 1) && decide (0x8000 ≤ A.pc + 1 + 1) &&
  if op == 0x95 || op == 0x94 || op == 0xD6 || op == 0xF6 then A.x.isK && hit (SideRange.zop E A + A.x.v).toUInt16
  else if op == 0x9D || op == 0xDE || op == 0xFE || op == 0x7E then A.x.isK && hit (SideRange.opnd E A + A.x.v.toUInt16)
  else if op == 0x99 then A.y.isK && hit (SideRange.opnd E A + A.y.v.toUInt16)
  else false

theorem not_hits {E : Env} {F : Nat × UInt8} {P : CP} {A : AS} {m : Machine} (hs : Sim E F A m) (hm : MissA P m) : hitsPtr P E A = false := by
  cases hh : hitsPtr P E A with
  | false => rfl
  | true =>
    exfalso
    unfold hitsPtr at hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨hp1, hp2⟩, hh⟩ := hh
    have hop : PipeWrites.opAt m = SideRange.opA E A := by unfold PipeWrites.opAt SideRange.opA; rw [hs.prg, hs.mask, hs.pc]
    have hoa : PositionKeep.operandAt m.prg m.prgMask m.pc = SideRange.opnd E A := by
      unfold PositionKeep.operandAt SideRange.opnd; rw [hs.prg, hs.mask, hs.pc]
    have hz : opnd1 m = SideRange.zop E A := by unfold opnd1 SideRange.zop; rw [hs.prg, hs.mask, hs.pc]
    have hp1' : 0x8000 ≤ m.pc + 1 := by rw [hs.pc]; exact hp1
    have hp2' : 0x8000 ≤ m.pc + 1 + 1 := by rw [hs.pc]; exact hp2
    have hit : ∀ t, PipeWrites.wTarget (PipeWrites.opAt m) m = some t → (decide (t < 0x2000) && (ptrI P).contains (t &&& 0x7FF).toNat) = true → False := by
      intro t ht hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hc
      exact hm t ht hc.1 hc.2
    unfold PipeWrites.wTarget at hit
    rw [hop] at hit
    generalize SideRange.opA E A = op at hh hit
    by_cases c1 : (op == 0x95 || op == 0x94 || op == 0xD6 || op == 0xF6) = true
    · rw [if_pos c1] at hh hit
      simp only [Bool.and_eq_true] at hh
      obtain ⟨hk, hc⟩ := hh
      have hx : m.x = A.x.v := PipeEntryRule.known_eq hk hs.x
      refine hit _ rfl ?_
      rw [zpx_eq (by omega), hz, hx]
      exact Bool.and_eq_true _ _ ▸ hc
    · rw [if_neg c1] at hh hit
      by_cases c2 : (op == 0x9D || op == 0xDE || op == 0xFE || op == 0x7E) = true
      · rw [if_pos c2] at hh hit
        simp only [Bool.and_eq_true] at hh
        obtain ⟨hk, hc⟩ := hh
        have hx : m.x = A.x.v := PipeEntryRule.known_eq hk hs.x
        refine hit _ rfl ?_
        rw [PushTimer.abx_t hp1' hp2', hoa, hx]
        exact Bool.and_eq_true _ _ ▸ hc
      · rw [if_neg c2] at hh hit
        by_cases c3 : (op == 0x99) = true
        · rw [if_pos c3] at hh hit
          simp only [Bool.and_eq_true] at hh
          obtain ⟨hk, hc⟩ := hh
          have hy : m.y = A.y.v := PipeEntryRule.known_eq hk hs.y
          refine hit _ rfl ?_
          rw [PushTimer.aby_t hp1' hp2', hoa, hy]
          exact Bool.and_eq_true _ _ ▸ hc
        · rw [if_neg c3] at hh
          cases hh

/-- **The split of the walk**: as `AreaCastle.spC`, but with nothing taken from `Good`: at the places where `AreaCastle.spC` forgets the offsets, they are
forgotten back to "even" (`forgetE`); at a load or an increment of the area data's offset (`LDY abs`, `LDA abs`, `INC abs`) and at the decoder's load of an
object's offset, the offset is split into the values its known bits allow (`AreaCastle.splitAt`); bit 7 of an object's length at its loads, as there;
elsewhere `spSt`, without the pieces whose store with a known target writes the pointer (`hitsPtr`, by `MissA`) -/
def spI (sy : Syms) (m0 : Machine) (P : CP) (E : Env) (A : AS) : List AS :=
  if (A.pc == P.jsrD && A.a.isK && A.a.v != P.castleIdx) || A.pc == P.retD || (A.pc == P.rdyD && AreaCastle.oldObj P A) then [forgetEO P A]
  else if A.pc == P.chkL then [forgetE P A]
  else if SideRange.opA E A == 0xBD && SideRange.opnd E A == P.aolA && A.x.isK && decide (A.x.v.toNat < 3) then AreaCastle.splitBit A (P.aol + A.x.v.toNat)
  else if (SideRange.opA E A == 0xAC || SideRange.opA E A == 0xAD || SideRange.opA E A == 0xEE) && SideRange.opnd E A == P.adoA then AreaCastle.splitAt A P.ado
  else if A.pc == P.ldyB && A.x.isK && decide (A.x.v.toNat < 3) then AreaCastle.splitAt (A.setK P.ado (evenB (A.getK P.ado))) (P.aob + A.x.v.toNat)
  else (spSt sy m0 E A).filter fun B => !hitsPtr P E B

/-- the split covers each machine that meets `MissA` and `StairIn` -/
theorem cov_spI {m0 : Machine} {P : CP} {E : Env} {F : Nat × UInt8} (hb : ∀ d ∈ offs P, d < 2048) (hc : P.aol + 2 < 2048) :
    SideAcross.CovH E F (fun m => MissA P m ∧ StairIn sy m0 m) (spI sy m0 P E) := by
  intro A m hH hs
  have ha : P.ado < 2048 := hb _ (by simp [offs])
  have hb2 : P.aob + 2 < 2048 := hb _ (by simp [offs])
  unfold spI
  split
  · exact ⟨forgetEO P A, List.mem_singleton_self _, sim_forgetE (P := P) { hs with y := mem_top _ } hb, rfl⟩
  split
  · exact ⟨forgetE P A, List.mem_singleton_self _, sim_forgetE hs hb, rfl⟩
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact AreaCastle.cov_splitBit hs _ (AreaCastle.lt3 h.2 _ hc)
  split
  · exact AreaCastle.cov_splitAt hs _ ha
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hs' := SideRange.sim_setK_same hs (d := P.ado) (mem_evenB (hs.ram P.ado ha))
    obtain ⟨B, hB, hsB, hk⟩ := AreaCastle.cov_splitAt hs' (P.aob + A.x.v.toNat) (AreaCastle.lt3 h.2 _ hb2)
    exact ⟨B, hB, hsB, hk.trans rfl⟩
  · obtain ⟨B, hB, hsB, hk⟩ := cov_spSt (sy := sy) (m0 := m0) A m hH.2 hs
    refine ⟨B, List.mem_filter.2 ⟨hB, ?_⟩, hsB, hk⟩
    rw [not_hits hsB hH.1]
    rfl

/-! ## The start of the walk, its guard and the test at the frame's end -/

/-- the state at the scroll handler's call with the facts of `Inv` known: the pointer with its value, the offsets even -/
def setI (P : CP) (A : AS) : AS := (offs P).foldl (fun A d => A.setK d ⟨0, 1⟩) (AreaCastle.setPtr P A)

theorem sim_setEven {E : Env} {F : Nat × UInt8} {m : Machine} : ∀ (l : List Nat) (A : AS), Sim E F A m → (∀ d ∈ l, m.ram.get! d &&& 1 = 0) →
    Sim E F (l.foldl (fun A d => A.setK d ⟨0, 1⟩) A) m
  | [], _, hs, _ => hs
  | d :: t, A, hs, hl => by
    simp only [List.foldl_cons]
    refine sim_setEven t _ (SideRange.sim_setK_same hs ?_) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    show m.ram.get! d &&& 1 = 0 &&& 1
    rw [hl d List.mem_cons_self]
    rfl

theorem sim_setI {E : Env} {F : Nat × UInt8} {P : CP} {A : AS} {m : Machine} (hs : Sim E F A m) (hI : Inv P m) : Sim E F (setI P A) m := by
  unfold setI
  refine sim_setEven _ _ ?_ hI.2.2
  unfold AreaCastle.setPtr
  refine SideRange.sim_setK_same (SideRange.sim_setK_same hs ?_) ?_
  · rw [hI.1]; exact mem_known_self _
  · rw [hI.2.1]; exact mem_known_self _

/-- **The test at the frame's end**: the pointer known with its value, the four offsets known even -/
def finI (P : CP) (B : AS) : Bool :=
  (B.getK P.apZ.toNat).isK && (B.getK P.apZ.toNat).v == P.pv.toUInt8 && (B.getK (P.apZ + 1).toNat).isK &&
    (B.getK (P.apZ + 1).toNat).v == (P.pv >>> 8).toUInt8 && (offs P).all fun d => (B.getK d).k &&& 1 == 1 && (B.getK d).v &&& 1 == 0

theorem inv_of_fin {E : Env} {F : Nat × UInt8} {P : CP} {B : AS} {m : Machine} (hp : ∀ d ∈ bytes P, d < 2048) (hs : Sim E F B m) (h : finI P B = true) :
    Inv P m := by
  simp only [finI, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, fun d hd => ?_⟩
  · rw [PipeEntryRule.known_eq h1 (hs.ram _ (hp _ (by simp [bytes, ptrI])))]; exact h2
  · rw [PipeEntryRule.known_eq h3 (hs.ram _ (hp _ (by simp [bytes, ptrI])))]; exact h4
  · have g := h5 d hd
    exact low_of_mem (hs.ram d (hp d (List.mem_append_right _ hd))) g.1 g.2

/-- **The walk's guard**: `SideAcross.guardA` with the pointer's two bytes protected -/
def guardI (sy : Syms) (m0 : Machine) (P : CP) : PipeWrites.Guard :=
  { SideAcross.guardA sy m0 with prot := ptrI P ++ (SideAcross.guardA sy m0).prot }

set_option maxRecDepth 100000 in
/-- `CleanK` of the walk's guard, from `CleanK` of `FrameKeep.guardE`, `SideAcross.MissB` and `MissA` -/
theorem cleanK_I {m0 : Machine} {P : CP} {q : UInt16} {m : Machine} (h : FrameKeep.CleanK (FrameKeep.guardE sy m0) q m) (hb : SideAcross.MissB sy m)
    (ha : MissA P m) : FrameKeep.CleanK (guardI sy m0 P) q m :=
  have hA := SideAcross.cleanK_A h hb
  ⟨fun t ht hq => SideAcross.plain_app (hA.store t ht hq) (ha t ht), hA.read, hA.jump, hA.time⟩

/-! ## The walk's table and the checks -/

/-- the search from the states at the scroll handler's call `starts` (no part of the proof) -/
def searchW (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : PrevKeep.PS :=
  let S := FrameKeep.spotOf sy m0
  let G := guardI sy m0 P
  let E := PipeEntryRule.envOf m0
  let key := AreaCastle.keyC sy P S G
  let X := starts.foldl (SideRange.routeB S G (AreaCastle.fbOf P) key) {}
  (SideAcross.searchI S G E key (aRows E).toArray (spI sy m0 P E) (AreaCastle.okC sy) (FrameKeep.ctlI sy) (AreaCastle.fbOf P) (AreaCastle.fbOf P) []
    SideRange.wLim 1000000000 { P := { X } }).1.P

/-- **The walk's table**, from the states at the scroll handler's call `starts` -/
def cfgW (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := guardI sy m0 P
  let E := PipeEntryRule.envOf m0
  let key := AreaCastle.keyC sy P S G
  let q := FrameKeep.tableOfKW key (searchW sy m0 P starts).X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spI sy m0 P E, ok := AreaCastle.okC sy }

/-- the state where the walk starts, from a state of the first walk at the scroll handler's call: the two bytes of `SideAcross.InvB` and the facts of `Inv` -/
def startW (sy : Syms) (P : CP) (B : AS) : AS := setI P (SideAcross.setB sy B)

/-- what the first walk asks at the scroll handler's call: the walk of this file succeeds, with `finI` at the frame's end -/
def atW (sy : Syms) (P : CP) (C : SideRange.CfgR) (B : AS) : Bool :=
  AreaCastle.walkC C (AreaCastle.fbOf P) (FrameKeep.ctlI sy) (finI P) FrameKeep.fuelK (startW sy P B)

/-- the walk of the pause bit up to the cut, then the first walk to the scroll handler's call, then the walk of this file -/
def cfgPW (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) (P : CP) (C : SideRange.CfgR) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atW sy P C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check on the ROM of the walk**: the walk of the pause bit up to the cut, from there the first walk of `AfterKeep` to the scroll handler's call, from there
the walk of this file to the frame's end -/
def checkW (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P1
  let C := cfgW sy m0 P (P1.stops.toList.map (startW sy P))
  (AreaCastle.fbOf P).all (fun i => decide (i < 2048)) && (bytes P).all (fun i => decide (i < 2048)) && CtrlKeep.ctrlCheck1 (cfgPW sy m0 v q C1 P C) &&
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atW sy P C) FrameKeep.fuelK) &&
    AreaCastle.tableOKC C (AreaCastle.fbOf P) (FrameKeep.ctlI sy) (finI P) FrameKeep.fuelK

/-- the jumpspring's byte, as a RAM index -/
def springI (sy : Syms) : Nat := (sy.JumpspringAnimCtrl &&& 0x7FF).toNat

/-- the jumpspring's byte watched 0 -/
def springW (sy : Syms) : List FrameKeep.Watch := [(springI sy, 0xFF, 0)]

/-- **The walk's table for the byte `b` from the cut to the scroll handler**, as `PlaceKeep.pbCfg`, with the jumpspring's byte known to be 0 at the cut and kept
by the search: the player's move routine then takes the index 0, and its stores through `X` have known targets -/
def pbCfgS (sy : Syms) (m0 : Machine) (v : UInt8) (b : Nat) (cuts : List AS) : FrameKeep.CfgK :=
  let S := FrameKeep.spotOf sy m0
  let G := FrameKeep.guardF sy m0
  let E := { PipeEntryRule.envOf m0 with rkI := b }
  let W := CtrlKeep.watchA sy m0 v
  let key := PrevKeep.keyP S G W
  let P := PrevKeep.searchFrom sy m0 E (CtrlKeep.spareI sy m0) [springI sy] W (FrameKeep.ctlI sy) (fun A => A.pc == sy.PlayerSubs)
    (cuts.map fun B => AfterKeep.rkOn (CtrlKeep.toA W (CtrlKeep.valA sy v ++ springW sy) B))
  let q := AfterKeep.tableBut key sy.PlayerSubs P.X
  { E, ops := (aRows E).toArray, S, G, W, t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, fin := fun _ => true }

/-- the walk of the pause bit up to the cut, and from the cut the walk with the byte followed to the scroll handler, the jumpspring's byte known 0 -/
def cfgPbS (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => PlaceKeep.walkQP C1 (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK
      (AfterKeep.rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v ++ springW sy) B)) }

/-- **The check on the ROM of the six bytes from the frame's start to the scroll handler's call**: for each, the walk of `CtrlKeep` up to the player's routine
or to the end of a frame that does not come there; for the four offsets the walk of `PlaceKeep` from there to the scroll handler; for the pointer's two bytes
the same walk with the jumpspring's byte known 0 -/
def checkF (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  let q0 := CtrlKeep.cutTable sy m0 false
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  sy.PlayerCtrlRoutine != sy.PlayerSubs && (bytes P).all (fun b => CtrlKeep.ctrlCheck1 (CtrlKeep.cfgOf sy m0 q0 b false)) &&
  (offs P).all (fun b => CtrlKeep.ctrlCheck1 (PlaceKeep.cfgPb sy m0 v q (PlaceKeep.pbCfg sy m0 v b cuts)) &&
    (PlaceKeep.pbCfg sy m0 v b cuts).t.all (PlaceKeep.walkQP (PlaceKeep.pbCfg sy m0 v b cuts) (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK)) &&
  (ptrI P).all (fun b => CtrlKeep.ctrlCheck1 (cfgPbS sy m0 v q (pbCfgS sy m0 v b cuts)) &&
    (pbCfgS sy m0 v b cuts).t.all (PlaceKeep.walkQP (pbCfgS sy m0 v b cuts) (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK))

/-- **The checks on the ROM of this file** -/
def check (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool := checkW sy m0 v P && checkF sy m0 v P

theorem check_parts {m0 : Machine} {v : UInt8} {P : CP} (h : check sy m0 v P = true) : checkW sy m0 v P = true ∧ checkF sy m0 v P = true := by
  simpa only [check, Bool.and_eq_true] using h

/-! ## On the ROM: one frame -/

section Frame
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {m0 : Machine}

/-- **The six bytes at the player's routine** are those of the frame's start (as `SideAcross.keep_cutA`) -/
theorem keep_cutI {v : UInt8} {P : CP} (hc : checkF sy m0 v P = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) {k : Nat}
    (hk : (trace m i k).pc = sy.PlayerCtrlRoutine) (hf : (trace m i k).frame = m.frame)
    (hfirst : ∀ j, j < k → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) : ∀ x ∈ bytes P, (trace m i k).ram.get! x = m.ram.get! x := by
  intro b hb
  simp only [checkF, Bool.and_eq_true, List.all_eq_true] at hc
  have hb1 := hc.1.1.2 b hb
  obtain ⟨B, hB, hs⟩ := CtrlKeep.at_cut (C := CtrlKeep.cfgOf sy m0 (CtrlKeep.cutTable sy m0 false) b false) hb1 rfl rfl rfl
    (CtrlKeep.cfg_start _ _ false h0) hcl hk hf hfirst
  simp only [CtrlKeep.atCut, Bool.and_eq_true, Bool.not_eq_true'] at hB
  have h1 := hs.rkv hB.1.1.1.1.1.1
  rw [if_neg (by simp [hB.1.1.1.1.1.2])] at h1
  exact h1

/-- **A frame in control that does not come to the player's routine keeps the six bytes** (as `CtrlKeep.keep_of_noCut`) -/
theorem keep_noCutI {v : UInt8} {P : CP} (hc : checkF sy m0 v P = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hn : ∀ k, (trace m i k).frame = m.frame → (trace m i k).pc ≠ sy.PlayerCtrlRoutine) : ∀ x ∈ bytes P, (frame m i).ram.get! x = m.ram.get! x := by
  intro b hb
  simp only [checkF, Bool.and_eq_true, List.all_eq_true] at hc
  have hb1 := hc.1.1.2 b hb
  rcases CtrlKeep.cut_or_end (C := CtrlKeep.cfgOf sy m0 (CtrlKeep.cutTable sy m0 false) b false) hb1 rfl rfl rfl (CtrlKeep.cfg_start _ _ false h0) hcl with
    ⟨k, h1, h2, _, _⟩ | ⟨B, hB, hs⟩
  · exact absurd h1 (hn k h2)
  · simp only [CtrlKeep.endR, Bool.and_eq_true, Bool.not_eq_true'] at hB
    have h1 := hs.rkv hB.1.1
    rw [if_neg (by simp [hB.1.2])] at h1
    exact h1

/-- **A byte followed from the player's routine to the scroll handler** by a walk of `PlaceKeep` with the bits `V` known at the cut (the proof of
`PlaceKeep.keep_place`, for any such table) -/
theorem subs_gen (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} {q : CtrlKeep.Table} {x : Nat} {V : List FrameKeep.Watch} {C1 : FrameKeep.CfgK}
    (hE : C1.E = { PipeEntryRule.envOf m0 with rkI := x }) (hkl : C1.kl = C1.t.map PipeWrites.knownOf) (hops : C1.ops = (aRows C1.E).toArray)
    (hG : C1.G = FrameKeep.guardF sy m0) (hSp : C1.S = FrameKeep.spotOf sy m0)
    (h1 : CtrlKeep.ctrlCheck1 { CtrlKeep.cfgPz sy m0 q with
      after := fun B => (PlaceKeep.walkQP C1 (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK (AfterKeep.rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) V B))) } = true)
    (ht : C1.t.all (PlaceKeep.walkQP C1 (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK) = true) (hne1 : sy.PlayerCtrlRoutine ≠ sy.PlayerSubs)
    {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hV : FrameKeep.Watched V (trace m i n₀))
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    (trace m i k).ram.get! x = (trace m i n₀).ram.get! x := by
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  rcases CtrlKeep.cut_or_end2 (C := { CtrlKeep.cfgPz sy m0 q with
      after := fun B => (PlaceKeep.walkQP C1 (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK (AfterKeep.rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) V B))) })
      h1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with
    ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hsR := AfterKeep.sim_rkOn (b := x) hsA
    have hsR' : Sim C1.E (m.frame, (trace m i k₀).ram.get! x) (AfterKeep.rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) V B)) (trace m i k₀) := by
      rw [hE]; exact hsR
    have hcl' : ∀ j, FrameKeep.CleanK C1.G C1.S.store (trace m i j) := by rw [hG, hSp]; exact hcl
    have hw : PlaceKeep.walkQP C1 (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK
        (AfterKeep.rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) V B)) = true := hB2
    obtain ⟨k₁, hk1, hq1, _, _, hbt, B₁, hat, hs₁⟩ := PlaceKeep.qP_run (C := C1) ht hkl hops hw hsR' a2 a5 hcl' hx'
    have hkk : k = k₁ := by
      rcases Nat.lt_trichotomy k k₁ with h | h | h
      · exfalso
        by_cases e : k = k₀
        · subst e
          rw [a1] at hpc
          exact hne1 hpc
        · exact hbt k (by omega) h hpc
      · exact h
      · exact absurd hq1 (hb k₁ hk1 h)
    subst hkk
    simp only [EdgeStep.atRk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hat
    obtain ⟨⟨⟨hrk, hsp⟩, _⟩, _⟩ := hat
    have e := hs₁.rkv hrk
    rw [if_neg (by simp [hsp])] at e
    rw [hE] at e
    exact e
  · exact absurd harr (hno n₀ hf0)

theorem springW_lt : ∀ w ∈ springW sy, w.1 < 2048 := by
  intro w hw
  simp only [springW, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  exact PipeTransitionAll.mask_lt _

/-- **The six bytes at the scroll handler** are those at the player's routine, when the jumpspring's byte is 0 there -/
theorem keep_subsI (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} {P : CP} (hp : checkF sy m0 v P = true) {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hsp : peek (trace m i n₀) sy.JumpspringAnimCtrl = 0)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    ∀ x ∈ bytes P, (trace m i k).ram.get! x = (trace m i n₀).ram.get! x := by
  simp only [checkF, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hp
  generalize CtrlKeep.cutTable sy m0 true = q at hp
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp
  obtain ⟨⟨⟨hne1, _⟩, ho⟩, hpt⟩ := hp
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have hV := EdgeStep.watched_at hc h0 hclK hv harr hf0 hfirst
  intro x hx'
  rcases List.mem_append.1 hx' with hxp | hxo
  · obtain ⟨h1, ht⟩ := hpt x hxp
    have hVS : FrameKeep.Watched (CtrlKeep.valA sy v ++ springW sy) (trace m i n₀) := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact hV w hw
      · simp only [springW, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        show (trace m i n₀).ram.get! (springI sy) &&& 0xFF = 0 &&& 0xFF
        rw [FrameKeep.and_ff, FrameKeep.and_ff]
        exact hsp
    exact subs_gen (C1 := pbCfgS sy m0 v x cuts) hc rfl rfl rfl rfl rfl h1 ht hne1 h0 hcl hx harr hf0 hfirst hVS hk hpc hb
  · obtain ⟨h1, ht⟩ := ho x hxo
    exact subs_gen (C1 := PlaceKeep.pbCfg sy m0 v x cuts) hc rfl rfl rfl rfl rfl h1 ht hne1 h0 hcl hx harr hf0 hfirst hV hk hpc hb

/-- **One frame in control that comes to the player's routine keeps `Inv`, and the castle's start row is at most 10 from the scroll handler's call on.** The
frame starts in the idle loop in control with `Inv`, the jumpspring's byte 0 and `SideAcross.FactsAt`; its instructions meet `CleanK` of `FrameKeep.guardE`,
write neither the routine, nor the mode, nor the task by its address, and meet `StairIn`; from the scroll handler's call on they meet `MissA`. It comes to the
player's routine first at `n₀`. Then it comes to the scroll handler's call at `kq` (first after `n₀`), every instruction from there to its end meets
`SideAcross.CastleRow`, and it ends with `Inv`. `hr`, `ha` are the checks on the ROM. -/
theorem frame_inv {v : UInt8} {P : CP} (hr : check sy m0 v P = true) (ha : SideAcross.check sy m0 v = true) {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) (hsp : peek m sy.JumpspringAnimCtrl = 0) (hI : Inv P m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hA : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → MissA P (trace m i n))
    (hS : ∀ n, (trace m i n).frame = m.frame → StairIn sy m0 (trace m i n)) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      (∀ j, kq ≤ j → (trace m i j).frame = m.frame → SideAcross.CastleRow sy (trace m i j)) ∧ Inv P (frame m i) := by
  obtain ⟨hW, hFc⟩ := check_parts hr
  obtain ⟨_, hka⟩ := SideAcross.check_parts ha
  simp only [checkW, Bool.and_eq_true] at hW
  obtain ⟨⟨⟨⟨hl, hlb⟩, hp1⟩, hp2⟩, hp3⟩ := hW
  have hfb := AreaCastle.fb_lt hl
  have hbl : ∀ d ∈ bytes P, d < 2048 := by
    intro d hd
    have := List.all_eq_true.1 hlb d hd
    simpa using this
  have hob : ∀ d ∈ offs P, d < 2048 := fun d hd => hbl d (List.mem_append_right _ hd)
  have hcc : P.aol + 2 < 2048 := hfb _ (by simp [AreaCastle.fbOf])
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp3
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp3
  generalize AfterKeep.q1Search sy m0 v cuts = P1 at hp1 hp2 hp3
  rcases CtrlKeep.cut_or_end2 (C := cfgPW sy m0 v q (AfterKeep.q1Cfg sy m0 v P1) P (cfgW sy m0 P (P1.stops.toList.map (startW sy P))))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P1) (FrameKeep.ctlI sy) sy.PlayerSubs (atW sy P (cfgW sy m0 P (P1.stops.toList.map (startW sy P))))
        FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P1) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    -- the six bytes at the scroll handler's call are those of the frame's start
    have hspn : peek (trace m i k₀) sy.JumpspringAnimCtrl = 0 :=
      ((CtrlKeep.ctrl_keep hc h0 hclK a1 a2 a4).keep sy.JumpspringAnimCtrl (by simp [CtrlKeep.keepA])).trans hsp
    have e1 := keep_cutI hFc h0 hclK a1 a2 a4
    have e2 := keep_subsI hc hFc h0 hclF hx hv a1 a2 a4 hspn (Nat.le_of_lt hkq) hqq hbq
    have hIq : Inv P (trace m i kq) := inv_of_eq hI (fun d hd => (e2 d hd).trans (e1 d hd))
    -- the two bytes of `SideAcross.InvB` there
    have f1 := SideAcross.keep_cutA hka h0 hclK a1 a2 a4
    have f2 := SideAcross.keep_subsA hc hka h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have hIB : SideAcross.InvB sy (trace m i kq) := by
      unfold SideAcross.InvB
      rw [f2 (SideAcross.bcpI sy) (by simp), f2 (SideAcross.sdoI sy) (by simp), f1 (SideAcross.bcpI sy) (by simp), f1 (SideAcross.sdoI sy) (by simp)]
      exact hF.1
    have hsS := sim_setI (P := P) (SideAcross.sim_setB hsq hIB) hIq
    have hw1 : AreaCastle.walkC (cfgW sy m0 P (P1.stops.toList.map (startW sy P))) (AreaCastle.fbOf P) (FrameKeep.ctlI sy) (finI P) FrameKeep.fuelK
        (startW sy P Bq) = true := hatq
    obtain ⟨hall, Bf, hfin, hsf⟩ := AreaCastle.okC_all (C := cfgW sy m0 P (P1.stops.toList.map (startW sy P))) (H := fun m => MissA P m ∧ StairIn sy m0 m)
      hfb (cov_spI (m0 := m0) hob hcc) hp3 rfl rfl hw1 hsS hfq hdq
      (fun j hj hfj => cleanK_I (hcl j) (hF.2 j hfj) (hA kq j (Nat.le_of_lt hkq) hj hqq hfj))
      (fun j hj hfj => ⟨hA kq j (Nat.le_of_lt hkq) hj hqq hfj, hS j hfj⟩) hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, fun j hj hfj => ?_, inv_of_fin hbl hsf hfin⟩
    obtain ⟨B', hsB, hok⟩ := hall j hj hfj
    exact AreaCastle.okC_row hsB hok
  · exact absurd harr (hno n₀ hf0)

end Frame

end Smbrta.AreaInv
