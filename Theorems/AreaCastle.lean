import Theorems.SideAcross

/-!
# Above ground: the castle's start row from the area's data, on a frame whose area parser reads the area's data

The field `OnFrames.castleRow` (round 36) asks that at the head of the castle's loop of rows (`CRendLoop`) the row (`X`) is at most 10 (`SideAcross.CastleRow`).
The row is the low nybble of the castle object's second byte in the area's data. The area parser reads the data through the area data's pointer at an
object's offset (the area data's offset for a new object, an object's offset for one it has begun); it decodes the object's two bytes, dispatches on them, and
the castle's routine reads the second byte again through the object's offset.

Here a walk from the scroll handler's call to the frame's end follows that exactly (`castle_frame`), on a frame where each such read and load is `Good`: a read
through the area data's pointer sees the pointer of the machine at control, and a load of the area data's offset or of an object's offset at the decoder gives
an even value at most the offset of the area data's end mark. At such an instruction the walk sets the pointer to its value and splits the offset into its
even values up to the end mark's offset (`spC`, by `Good`), and it splits bit 7 of an object's length at its loads, so that the parser's two tests of it
agree. So the parser's reads of the area's data give exact bytes, and the walk knows which object it decodes and, at the castle's routine, the row. It forgets
the offsets where that lets states join (after the decoder, at the dispatch for another routine than the castle's, at the loop's test of the length). In the
area's data no castle object at an even offset up to the end mark starts at a row above 10; the walk checks the row at the loop's head (`okC`).

So `OnFrames.castleRow` is asked only on a frame that has an instruction that is not `Good` (round 39: the field is gone, every frame keeps the facts of `Good`
and the row is a theorem on every frame, `AreaInv.frame_inv`; the route no longer uses `castle_frame`). The walk keeps nothing across frames. The search that makes the
table is no part of the proof; the check is `check`. There is no game data in this file: the bytes, the loads and the routines are symbols or found in the
program (`placesOf`), the end mark is read from the program, and the pointer's value is read from the machine at control. Page: `1-1/e-2-10-3-28-AreaCastle.md`.
-/

namespace Smbrta.AreaCastle

open TaintRun
open PipeTransitionAll (go)
open AfterKeep (walkQ1)

variable {sy : Syms}

/-! ## The walk: `SideAcross.walkP` with a test at the frame's end -/

/-- **The walk**: `SideAcross.walkP`, with `SideAcross.fixP` of the bytes `fb` after each step, and the test `fin` at the frame's end -/
def walkC (C : SideRange.CfgR) (fb l : List Nat) (fin : AS → Bool) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => FrameKeep.storesTo l C.E.prg C.E.mask A.pc || (C.ok A && ((FrameKeep.preK C.S C.G A).flatMap C.sp).all fun A₁ =>
    !isRkDec C.E A₁.pc (LagFrames.opOf C.E A₁) && (FrameKeep.kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B0 =>
      if (SideAcross.fixP C.E fb A₁ B0).k == A.k then
        (C.cut.get! (SideAcross.fixP C.E fb A₁ B0).pc.toNat != 0 && SideRange.coverR C (SideAcross.fixP C.E fb A₁ B0)) ||
          walkC C fb l fin n (SideAcross.fixP C.E fb A₁ B0)
      else fin (SideAcross.fixP C.E fb A₁ B0))

/-- the table's check: from each piece of each state, the walk succeeds -/
def tableOKC (C : SideRange.CfgR) (fb l : List Nat) (fin : AS → Bool) (Fu : Nat) : Bool :=
  C.t.all fun D => (SideRange.pieces C.W D).all (walkC C fb l fin Fu)

section
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {C : SideRange.CfgR} {fb l : List Nat} {fin : AS → Bool} {Fu : Nat} {F : Nat × UInt8}

/-- `A` covers `m`, and a walk from `A` succeeds -/
def LiveC (C : SideRange.CfgR) (fb l : List Nat) (fin : AS → Bool) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ ∃ n, walkC C fb l fin n A = true

theorem cover_liveC (ht : tableOKC C fb l fin Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) {B : AS} {m : Machine} (hs : Sim C.E F B m)
    (h : SideRange.coverR C B = true) : ∃ D, LiveC C fb l fin F D m ∧ D.k = B.k := by
  unfold SideRange.coverR at h
  obtain ⟨i, _, h2⟩ := List.any_eq_true.1 h
  split at h2
  · rename_i D l' e1 e2
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e1
    have hl : l' = PipeWrites.knownOf D := by
      rw [hkl] at e2
      rw [Array.getElem?_map, e1] at e2
      exact (Option.some.inj e2).symm
    rw [hl] at h2
    simp only [Bool.and_eq_true] at h2
    have hle := PipeWrites.leK_le h2.1
    have hsD := sim_le hle hs
    have hb := SideRange.bok_of_leB hs h2.2
    obtain ⟨P, hP, hsP, hkP⟩ := SideRange.pieces_cov C.W hsD hb
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    exact ⟨P, ⟨hsP, Fu, List.all_eq_true.1 hall P hP⟩, by rw [hkP]; exact (PipeWrites.le_k hle).symm⟩
  · cases h2

/-- **One step of the walk**: `ok` holds, and the next machine is covered by a live state in the same frame, or it starts the next frame and a state that
`fin` accepts covers it -/
theorem live_stepC {H : Machine → Prop} (hfb : ∀ i ∈ fb, i < 2048) (hsp : SideAcross.CovH C.E F H C.sp) (ht : tableOKC C fb l fin Fu = true)
    (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray) {A : AS} {m : Machine} (hl : LiveC C fb l fin F A m)
    (hh : FrameKeep.CleanK C.G C.S.store m) (hH : H m) (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false) :
    C.ok A = true ∧
    ((∃ A', LiveC C fb l fin F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot) ∨
      ((go step m).2.frame = m.frame + 1 ∧ ∃ B, fin B = true ∧ Sim C.E F B (go step m).2)) := by
  obtain ⟨hs, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkC] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    simp only [walkC, hx', Bool.false_or, Bool.and_eq_true] at hw0
    obtain ⟨hokA, hw1⟩ := hw0
    refine ⟨hokA, ?_⟩
    obtain ⟨A₀, hA0, hs0, hk0⟩ := FrameKeep.cov_preK hh hs
    obtain ⟨A₁, hA1, hs1, hk1'⟩ := hsp A₀ m hH hs0
    have hA : A₁ ∈ (FrameKeep.preK C.S C.G A).flatMap C.sp := List.mem_flatMap.2 ⟨A₀, hA0, hA1⟩
    have hk1 : A₁.k = A.k := hk1'.trans hk0
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw1
    obtain ⟨hd, hw2⟩ := hw1 A₁ hA
    obtain ⟨r, hr, hB⟩ := AfterKeep.s_kstepL hops hd hh hs1
    have hw3 := hw2 r hr
    cases r with
    | none => simp at hw3
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      have h1' := SideAcross.fixP_sim hfb hs1 h1
      have hkf := SideAcross.fixP_k C.E fb A₁ B
      dsimp only at hw3
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · left
        have e : (SideAcross.fixP C.E fb A₁ B).k = A.k := by rw [hkf, k1, hk1]
        rw [if_pos (by simp [e])] at hw3
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hw3
        rcases hw3 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hk⟩ := cover_liveC ht hkl h1' h3
          exact ⟨D, hD, by rw [hk, e], k2, k3⟩
        · exact ⟨_, ⟨h1', n, h3⟩, e, k2, k3⟩
      · right
        have e : (SideAcross.fixP C.E fb A₁ B).k ≠ A.k := by rw [hkf, k1, hk1]; omega
        rw [if_neg (by simp [e])] at hw3
        exact ⟨k2, _, hw3, h1'⟩

/-- **The walk from `k` to the frame's end**: each instruction of the frame from `k` on meets `ok` in a state that covers it, and a state that `fin`
accepts covers the machine at the frame's end. `CleanK` of the walk's guard is asked of each instruction from `k` on, in the frame. -/
theorem okC_all {H : Machine → Prop} (hfb : ∀ i ∈ fb, i < 2048) (hsp : SideAcross.CovH C.E F H C.sp) (ht : tableOKC C fb l fin Fu = true)
    (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray)
    {m : Machine} {i : UInt8} {k Fu' : Nat} {A : AS} (hw : walkC C fb l fin Fu' A = true)
    (hs : Sim C.E F A (trace m i k)) (hf : (trace m i k).frame = m.frame) (hd : m.fdot + 3 * k ≤ (trace m i k).fdot)
    (hcl : ∀ j, k ≤ j → (trace m i j).frame = m.frame → FrameKeep.CleanK C.G C.S.store (trace m i j))
    (hH : ∀ j, k ≤ j → (trace m i j).frame = m.frame → H (trace m i j))
    (hx : ∀ j, FrameKeep.storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) :
    (∀ j, k ≤ j → (trace m i j).frame = m.frame → ∃ B, Sim C.E F B (trace m i j) ∧ C.ok B = true) ∧
      ∃ B, fin B = true ∧ Sim C.E F B (frame m i) := by
  have key : ∀ d, (∃ A, LiveC C fb l fin F A (trace m i (k + d)) ∧ (trace m i (k + d)).frame = m.frame ∧ m.fdot + 3 * (k + d) ≤ (trace m i (k + d)).fdot) ∨
      ((trace m i (k + d)).frame = m.frame + 1 ∧ ∃ B, fin B = true ∧ Sim C.E F B (trace m i (k + d))) := by
    intro d
    induction d with
    | zero => exact Or.inl ⟨A, ⟨hs, Fu', hw⟩, hf, hd⟩
    | succ d ih =>
      rcases ih with ⟨A, h1, h2, h3⟩ | ⟨h1, B, h2, h4⟩
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true) := by simp [h2, hh]
        have e : trace m i (k + (d + 1)) = (go step (trace m i (k + d))).2 := by
          show PipeEntryRule.nxt (m.frame + 1) (trace m i (k + d)) = _
          simp only [PipeEntryRule.nxt, if_neg hn]
        rw [e]
        rcases (live_stepC hfb hsp ht hkl hops h1 (hcl (k + d) (by omega) h2) (hH (k + d) (by omega) h2) (hx (k + d))).2 with
          ⟨A', a1, _, a3, a4⟩ | ⟨a1, B, a2, a3⟩
        · exact Or.inl ⟨A', a1, by rw [a3, h2], by omega⟩
        · exact Or.inr ⟨by rw [a1, h2], B, a2, a3⟩
      · have hst : ((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true := by simp [h1]
        rw [show k + (d + 1) = k + d + 1 by omega, PipeEntryRule.trace_stop hst 1]
        exact Or.inr ⟨h1, B, h2, h4⟩
  refine ⟨fun j hj hfj => ?_, ?_⟩
  · rcases key (j - k) with ⟨A, h1, h2, _⟩ | ⟨h1, _⟩
    · rw [show k + (j - k) = j by omega] at h1 h2
      exact ⟨A, h1.1, (live_stepC hfb hsp ht hkl hops h1 (hcl j hj hfj) (hH j hj hfj) (hx j)).1⟩
    · rw [show k + (j - k) = j by omega] at h1
      omega
  · have hk : k < fuelPerFrame := by
      have a1 := hs.hi
      have a2 := hs.lim
      have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
      omega
    rw [PipeEntryRule.frame_trace]
    rcases key (fuelPerFrame - k) with ⟨A, h1, _, h4⟩ | ⟨_, B, h2, h4⟩
    · exfalso
      rw [show k + (fuelPerFrame - k) = fuelPerFrame by omega] at h1 h4
      have a1 := h1.1.hi
      have a2 := h1.1.lim
      have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
      omega
    · rw [show k + (fuelPerFrame - k) = fuelPerFrame by omega] at h4
      exact ⟨B, h2, h4⟩

end

/-! ## The places, and what a frame's instructions must be -/

/-- **The places of the area parser's bytes** (RAM indices and addresses), the pointer's value, and the decoder's load of an object's offset. The fields after
`aolA` are for the search only (the table's key): the places where `Y` and the zero page byte 0 are not in the key, the code where the key holds the three
object offsets, bytes that the key holds outside the area parser, the jump routine's code and the castle's index in the parser's table, and the parser's
dispatch. The fields after `retD` are for the search only. -/
structure CP where
  /-- the area data's pointer, as a zero page address (the high byte is next) -/
  apZ : UInt8
  /-- the pointer's value, that of the machine at control -/
  pv : UInt16
  /-- the area data's offset, its RAM index and its address -/
  ado : Nat
  adoA : UInt16
  /-- the three objects' offsets -/
  aob : Nat
  /-- the decoder's load of an object's offset (`LDY abs,X`) -/
  ldyB : UInt16
  /-- the three objects' lengths, and their address: bit 7 says whether the object is new -/
  aol : Nat
  aolA : UInt16
  /-- the offset of the area data's end mark: no load gives more -/
  endOff : Nat
  /-- the decoder's call of the jump routine, the index of the castle's routine in its table, and the instruction after the parser loop's call of the
  decoder: at these the walk forgets the exact offsets and `Y` (at the call, for another index than the castle's) -/
  jsrD : UInt16
  castleIdx : UInt8
  retD : UInt16
  /-- the parser loop's branch on bit 7 of the object's length: the offsets and `Y` are forgotten there when the object is not new -/
  rdyD : UInt16
  /-- the parser loop's test of the length after the decoder: the offsets are forgotten there -/
  chkL : UInt16
  /-- the slot of the object (`ObjectOffset`), as a RAM index -/
  oo : Nat
  /-- for the table's key only (no part of the proof): the places where `Y` and the zero page are left out of it, the places where the three object
  offsets are in it, the jump routine, the dispatch's first instruction and the two zero page bytes it adds -/
  dead : List UInt16
  regs : List (UInt16 × UInt16)
  jeLo : UInt16
  jeHi : UInt16
  runPc : UInt16
  z0 : Nat
  z7 : Nat
  deriving Inhabited

/-- the operand byte of the instruction at the machine's `pc` -/
def opnd1 (m : Machine) : UInt8 := m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat

/-- **What one instruction must be** for the walk of this file: a read `LDA (zp),Y` through the area data's pointer sees the pointer with its value; a load
`LDY abs` of the area data's offset loads an even value at most the end mark's offset; the decoder's load of an object's offset, with `X` below 3, loads an
even value at most the end mark's offset -/
def Good (P : CP) (m : Machine) : Prop :=
  (PipeWrites.opAt m = 0xB1 → opnd1 m = P.apZ → m.ram.get! P.apZ.toNat = P.pv.toUInt8 ∧ m.ram.get! (P.apZ + 1).toNat = (P.pv >>> 8).toUInt8) ∧
  (PipeWrites.opAt m = 0xAC → PositionKeep.operandAt m.prg m.prgMask m.pc = P.adoA → m.ram.get! P.ado &&& 1 = 0 ∧ (m.ram.get! P.ado).toNat ≤ P.endOff) ∧
  (m.pc = P.ldyB → m.x.toNat < 3 → m.ram.get! (P.aob + m.x.toNat) &&& 1 = 0 ∧ (m.ram.get! (P.aob + m.x.toNat)).toNat ≤ P.endOff)

/-- `Good`, for a program -/
def goodB (P : CP) (m : Machine) : Bool :=
  (PipeWrites.opAt m != 0xB1 || opnd1 m != P.apZ || (m.ram.get! P.apZ.toNat == P.pv.toUInt8 && m.ram.get! (P.apZ + 1).toNat == (P.pv >>> 8).toUInt8)) &&
    (PipeWrites.opAt m != 0xAC || PositionKeep.operandAt m.prg m.prgMask m.pc != P.adoA ||
      (m.ram.get! P.ado &&& 1 == 0 && decide ((m.ram.get! P.ado).toNat ≤ P.endOff))) &&
    (m.pc != P.ldyB || !decide (m.x.toNat < 3) ||
      (m.ram.get! (P.aob + m.x.toNat) &&& 1 == 0 && decide ((m.ram.get! (P.aob + m.x.toNat)).toNat ≤ P.endOff)))

/-! ## The split and the test of the walk -/

/-- the state with the byte `d` split into the values its known bits allow -/
def splitAt (A : AS) (d : Nat) : List AS :=
  if (A.getK d).isK then [A] else (SideRange.valsIn (A.getK d) 0 255).map fun v => A.setK d (AB.known v)

theorem cov_splitAt {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) (d : Nat) (hd : d < 2048) :
    ∃ B ∈ splitAt A d, Sim E F B m ∧ B.k = A.k := by
  unfold splitAt
  split
  · exact ⟨A, List.mem_singleton_self _, hs, rfl⟩
  · exact ⟨A.setK d (AB.known (m.ram.get! d)), List.mem_map.2 ⟨m.ram.get! d, SideRange.mem_valsAll (hs.ram d hd), rfl⟩,
      SideRange.sim_setK_same hs (mem_known_self _), rfl⟩

/-- a byte with bit 0 known to be 0, and its other known bits kept -/
def even0 (b : AB) : AB := ⟨b.v &&& 0xFE, b.k ||| 1⟩

theorem mem_even0 {b : AB} {x : UInt8} (h : b.mem x) (he : x &&& 1 = 0) : (even0 b).mem x := by
  rw [mem_iff] at h ⊢
  intro i hi
  have h1 := h i hi
  have h2 : (bt x i && bt 1 i) = bt 0 i := by
    have := bt_eq he i
    rw [bt_and] at this
    exact this
  unfold even0
  dsimp only
  rw [bt_and, bt_or, bt_one hi]
  have hfe : bt (0xFE : UInt8) i = decide (i ≠ 0) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hfe]
  rw [bt_one hi, bt_zero hi] at h2
  by_cases e : i = 0
  · subst e
    simp at h2 ⊢
    exact h2
  · simp [e]
    simpa using h1

/-- the state with bit 0 of the byte `d` known to be 0, split into its values from 0 to `hi` -/
def evenAt (A : AS) (d hi : Nat) : List AS :=
  if (even0 (A.getK d)).isK then [A.setK d (even0 (A.getK d))] else (SideRange.valsIn (even0 (A.getK d)) 0 hi).map fun v => A.setK d (AB.known v)

theorem cov_evenAt {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) (d hi : Nat) (hd : d < 2048) (he : m.ram.get! d &&& 1 = 0)
    (hh : (m.ram.get! d).toNat ≤ hi) : ∃ B ∈ evenAt A d hi, Sim E F B m ∧ B.k = A.k := by
  have hm := mem_even0 (hs.ram d hd) he
  unfold evenAt
  split
  · exact ⟨_, List.mem_singleton_self _, SideRange.sim_setK_same hs hm, rfl⟩
  · exact ⟨A.setK d (AB.known (m.ram.get! d)), List.mem_map.2 ⟨m.ram.get! d, SideRange.mem_valsIn hm (Nat.zero_le _) hh, rfl⟩,
      SideRange.sim_setK_same hs (mem_known_self _), rfl⟩

/-- a byte with bit 7 known to be `w` (`w` is 0 or `0x80`), and its other known bits kept -/
def with7 (b : AB) (w : UInt8) : AB := ⟨(b.v &&& 0x7F) ||| w, b.k ||| 0x80⟩

/-- the state with bit 7 of the byte `d` known: two pieces, unless it is known -/
def splitBit (A : AS) (d : Nat) : List AS :=
  if (A.getK d).k &&& 0x80 == 0x80 then [A] else [A.setK d (with7 (A.getK d) 0), A.setK d (with7 (A.getK d) 0x80)]

theorem mem_with7 {b : AB} {x : UInt8} (h : b.mem x) : (with7 b (if bt x 7 then 0x80 else 0)).mem x := by
  rw [mem_iff] at h ⊢
  intro i hi
  have h1 := h i hi
  unfold with7
  dsimp only
  have hw : bt (if bt x 7 = true then (0x80 : UInt8) else 0) i = (bt x 7 && decide (i = 7)) := by
    split
    · rename_i hx; rw [bt_80 hi, hx]; rfl
    · rename_i hx; rw [bt_zero hi]; simp at hx; simp [hx]
  rw [bt_or, bt_or, bt_and, hw, bt_80 hi, bt_7f hi]
  by_cases e : i = 7
  · subst e
    cases bt x 7 <;> simp
  · have e' : decide (i = 7) = false := by simp [e]
    have e2 : decide (i < 7) = true := by simp; omega
    rw [e', e2]
    simpa using h1

theorem cov_splitBit {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) (d : Nat) (hd : d < 2048) :
    ∃ B ∈ splitBit A d, Sim E F B m ∧ B.k = A.k := by
  unfold splitBit
  split
  · exact ⟨A, List.mem_singleton_self _, hs, rfl⟩
  · have hm := mem_with7 (hs.ram d hd)
    cases hx : bt (m.ram.get! d) 7
    · rw [hx] at hm
      exact ⟨_, List.mem_cons_self, SideRange.sim_setK_same hs hm, rfl⟩
    · rw [hx] at hm
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, SideRange.sim_setK_same hs hm, rfl⟩

/-- the state with the area data's pointer known with its value -/
def setPtr (P : CP) (A : AS) : AS := (A.setK P.apZ.toNat (AB.known P.pv.toUInt8)).setK (P.apZ + 1).toNat (AB.known (P.pv >>> 8).toUInt8)

/-- the state with the four offsets not known -/
def forgetK (P : CP) (A : AS) : AS :=
  (((A.setK P.ado AB.top).setK P.aob AB.top).setK (P.aob + 1) AB.top).setK (P.aob + 2) AB.top

/-- the state with the four offsets and `Y` not known -/
def forgetO (P : CP) (A : AS) : AS := forgetK P { A with y := AB.top }

theorem sim_forgetK {E : Env} {F : Nat × UInt8} {P : CP} {A : AS} {m : Machine} (hs : Sim E F A m) : Sim E F (forgetK P A) m :=
  SideRange.sim_setK_same (SideRange.sim_setK_same (SideRange.sim_setK_same (SideRange.sim_setK_same hs (mem_top _)) (mem_top _)) (mem_top _)) (mem_top _)

/-- the object of the slot (`ObjectOffset`) is known not to be new: bit 7 of its length known 0 -/
def oldObj (P : CP) (A : AS) : Bool :=
  (A.getK P.oo).isK && decide ((A.getK P.oo).v.toNat < 3) && (A.getK (P.aol + (A.getK P.oo).v.toNat)).k &&& 0x80 == 0x80 &&
    (A.getK (P.aol + (A.getK P.oo).v.toNat)).v &&& 0x80 == 0

/-- **The split of the walk**: at the decoder's call of the jump routine for another index than the castle's, after the parser loop's call of the decoder, and
at the parser loop's branch on bit 7 of the object's length when the object is not new, the four offsets and `Y` forgotten; at the parser loop's test of the
length, the four offsets forgotten; at a read through the area data's pointer, the pointer set to its value; at a load `LDA abs,X` of an object's length with `X`
known and below 3, bit 7 of that length into its two values (so that the decoder's two tests of it agree); at a load `LDY abs` of the area data's offset, the
offset into its even values; at the decoder's load of an object's offset, with `X` known and below 3, that offset into its even values; elsewhere
`SideLoop.spL` -/
def spC (sy : Syms) (P : CP) (E : Env) (A : AS) : List AS :=
  if (A.pc == P.jsrD && A.a.isK && A.a.v != P.castleIdx) || A.pc == P.retD || (A.pc == P.rdyD && oldObj P A) then [forgetO P A]
  else if A.pc == P.chkL then [forgetK P A]
  else if SideRange.opA E A == 0xB1 && SideRange.zop E A == P.apZ then [setPtr P A]
  else if SideRange.opA E A == 0xBD && SideRange.opnd E A == P.aolA && A.x.isK && decide (A.x.v.toNat < 3) then splitBit A (P.aol + A.x.v.toNat)
  else if SideRange.opA E A == 0xAC && SideRange.opnd E A == P.adoA then evenAt A P.ado P.endOff
  else if A.pc == P.ldyB && A.x.isK && decide (A.x.v.toNat < 3) then evenAt (A.setK P.ado AB.top) (P.aob + A.x.v.toNat) P.endOff
  else SideLoop.spL sy E A

theorem lt3 {n : Nat} (h : n < 3) (base : Nat) (hl : base + 2 < 2048) : base + n < 2048 := by omega

/-- the split covers each machine that meets `Good` -/
theorem cov_spC {P : CP} {E : Env} {F : Nat × UInt8} (ha : P.ado < 2048) (hb : P.aob + 2 < 2048) (hc : P.aol + 2 < 2048) :
    SideAcross.CovH E F (Good P) (spC sy P E) := by
  intro A m hG hs
  have hop : PipeWrites.opAt m = SideRange.opA E A := by unfold PipeWrites.opAt SideRange.opA; rw [hs.prg, hs.mask, hs.pc]
  have hz : opnd1 m = SideRange.zop E A := by unfold opnd1 SideRange.zop; rw [hs.prg, hs.mask, hs.pc]
  have hoa : PositionKeep.operandAt m.prg m.prgMask m.pc = SideRange.opnd E A := by unfold PositionKeep.operandAt SideRange.opnd; rw [hs.prg, hs.mask, hs.pc]
  unfold spC
  split
  · refine ⟨forgetO P A, List.mem_singleton_self _, ?_, rfl⟩
    have h1 : Sim E F { A with y := AB.top } m := { hs with y := mem_top _ }
    exact sim_forgetK h1
  split
  · exact ⟨forgetK P A, List.mem_singleton_self _, sim_forgetK hs, rfl⟩
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e1, e2⟩ := hG.1 (hop.trans h.1) (hz.trans h.2)
    refine ⟨setPtr P A, List.mem_singleton_self _, ?_, rfl⟩
    unfold setPtr
    refine PipeEntryRule.sim_setK' (PipeEntryRule.sim_setK' hs ?_) ?_
    · rw [e1]; exact mem_known_self _
    · rw [e2]; exact mem_known_self _
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact cov_splitBit hs _ (lt3 h.2 _ hc)
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e1, e2⟩ := hG.2.1 (hop.trans h.1) (hoa.trans h.2)
    exact cov_evenAt hs _ _ ha e1 e2
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hx : m.x = A.x.v := PipeEntryRule.known_eq h2 hs.x
    have hx3 : m.x.toNat < 3 := by rw [hx]; exact h3
    have he := hG.2.2 (hs.pc.trans h1) hx3
    rw [hx] at he
    exact cov_evenAt (SideRange.sim_setK_same hs (mem_top _)) _ _ (lt3 h3 _ hb) he.1 he.2
  · exact (SideLoop.cov_spL sy (F := F) A m hs)

/-- **What the walk asks at a state**: at the head of the castle's loop of rows the row (`X`) is at most 10 -/
def okC (sy : Syms) (A : AS) : Bool := A.pc != sy.CRendLoop || decide (A.x.maxv.toNat ≤ 10)

theorem okC_row {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) (h : okC sy A = true) : SideAcross.CastleRow sy m := by
  intro hpc
  unfold okC at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with h2 | h2
  · exact absurd (hs.pc.symm.trans hpc) h2
  · exact Nat.le_trans (UInt8.le_iff_toNat_le.1 (le_maxv hs.x)) h2

/-! ## The places -/

/-- the first `JSR target` from `a` on, within `n` bytes -/
def findJsr (m0 : Machine) (a target : UInt16) : Nat → UInt16
  | 0 => a
  | n + 1 => if romByte m0 a == 0x20 && romByte m0 (a + 1) == target.toUInt8 && romByte m0 (a + 2) == (target >>> 8).toUInt8 then a else findJsr m0 (a + 1) target n

/-- the word of the program at `a` -/
def wordAt (m0 : Machine) (a : UInt16) : UInt16 := (romByte m0 a).toUInt16 ||| ((romByte m0 (a + 1)).toUInt16 <<< 8)

/-- **The places**, from the symbols, the program and the machine at control `m0`: the area data's pointer and its value at `m0`; the parser loop's first
read through it, the compare after that read (its operand is the end mark), the first even offset of the end mark in the area's data at the pointer; the
loop's branch on bit 7 of the length after the read, the loop's call of the decoder and the jump after it to the test of the length; the decoder's load of an
object's offset (`LDY abs,X`) and its call of the jump routine with the castle routine's index in the table after it -/
def placesOf (sy : Syms) (m0 : Machine) : CP :=
  let pv := (m0.ram.get! sy.AreaData.toNat).toUInt16 ||| ((m0.ram.get! (sy.AreaData + 1).toNat).toUInt16 <<< 8)
  let rd := PipeEntryRule.findOp m0 sy.ProcessAreaData 0xB1 32
  let mark := romByte m0 (rd + 3)
  let endOff := (((List.range 128).find? fun i => romByte m0 (pv + (2 * i).toUInt16) == mark).map (2 * ·)).getD 254
  let call := findJsr m0 rd sy.DecodeAreaData 128
  let retD := call + 3
  let chkL := wordAt m0 (retD + 1)
  let ldyB := PipeEntryRule.findOp m0 sy.DecodeAreaData 0xBC 16
  let jsrD := findJsr m0 sy.DecodeAreaData sy.JumpEngine 255
  let castleIdx := ((List.range 64).find? fun i => wordAt m0 (jsrD + 3 + (2 * i).toUInt16) == sy.CastleObject).getD 0
  let runPc := jsrD - 5
  { apZ := sy.AreaData.toUInt8, pv, ado := sy.AreaDataOffset.toNat, adoA := sy.AreaDataOffset, aob := sy.AreaObjOffsetBuffer.toNat, ldyB,
    aol := sy.AreaObjectLength.toNat, aolA := sy.AreaObjectLength, endOff, jsrD, castleIdx := castleIdx.toUInt8, retD,
    rdyD := PipeEntryRule.findOp m0 rd 0x10 16, chkL, oo := sy.ObjectOffset.toNat,
    dead := [sy.ProcessAreaData, sy.ProcessAreaData + 2, retD, chkL, PipeEntryRule.findOp m0 chkL 0xCA 16, retD + 3, PipeEntryRule.findOp m0 ldyB 0x60 160],
    regs := [(sy.CastleObject, sy.WaterPipe), (sy.ChkLrgObjLength, sy.GetAreaObjXPosition)],
    jeLo := sy.JumpEngine, jeHi := PipeEntryRule.findOp m0 sy.JumpEngine 0x6C 32 + 1, runPc,
    z0 := (romByte m0 (runPc + 1)).toNat, z7 := (romByte m0 (runPc + 4)).toNat }

/-! ## The walk's table and the check -/

/-- the bytes that the walk takes back after a store through an index or a pointer (`SideAcross.fixP`), and that its search keeps: the zero page, the four
offsets and the three lengths -/
def fbOf (P : CP) : List Nat := SideRange.zKeep ++ [P.ado, P.aob, P.aob + 1, P.aob + 2, P.aol, P.aol + 1, P.aol + 2]

/-- **The table's key** (no part of the proof): `PrevKeep.keyP`, with in the code of `SideRange.residB` `X`, `Y`, the dispatch's two zero page bytes, the
slot (`ObjectOffset`) and bit 7 of its object's length (only `X` and the slot at the places `dead`), without `Y` at the dispatch when it is not the castle's;
with the three object offsets in the code of `regs` and in the jump routine for the castle's index -/
def keyC (sy : Syms) (P : CP) (S : FrameKeep.Spot) (G : PipeWrites.Guard) (A0 : AS) : Nat :=
  let oo := P.oo
  let runNC := A0.pc == P.runPc && (A0.getK P.z0).isK && (A0.getK P.z7).isK && (A0.getK P.z0).v + (A0.getK P.z7).v != P.castleIdx
  let A := if runNC then { A0 with y := AB.top } else A0
  let k0 := PrevKeep.keyP S G [] A
  let k := if SideRange.residB sy A.pc then
      if P.dead.contains A.pc then (k0 * 65536 + SideLoop.numB A.x) * 65536 + SideLoop.numB (A.getK oo)
      else
        let kp := (((k0 * 65536 + SideLoop.numB A.x) * 65536 + SideLoop.numB A.y) * 65536 + SideLoop.numB (A.getK P.z0)) * 65536 + SideLoop.numB (A.getK oo)
        let kp := kp * 65536 + SideLoop.numB (A.getK P.z7)
        if (A.getK oo).isK && decide ((A.getK oo).v.toNat < 3) then
          let d := P.aol + (A.getK oo).v.toNat
          kp * 4 + ((A.getK d).k >>> 7).toNat * 2 + (((A.getK d).v >>> 7) &&& ((A.getK d).k >>> 7) &&& 1).toNat
        else kp
    else k0
  let inJe := decide (P.jeLo ≤ A.pc) && decide (A.pc < P.jeHi) && A.a.isK && (A.a.v == P.castleIdx || A.a.v == P.castleIdx * 2)
  if inJe || P.regs.any (fun r => decide (r.1 ≤ A.pc) && decide (A.pc < r.2)) then
    [P.aob, P.aob + 1, P.aob + 2].foldl (fun k d => k * 65536 + SideLoop.numB (A.getK d)) k
  else k

/-- the search from the states at the scroll handler's call `starts` (no part of the proof) -/
def searchC (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : PrevKeep.PS :=
  let S := FrameKeep.spotOf sy m0
  let G := FrameKeep.guardE sy m0
  let E := PipeEntryRule.envOf m0
  let key := keyC sy P S G
  let X := starts.foldl (SideRange.routeB S G (fbOf P) key) {}
  (SideAcross.searchI S G E key (aRows E).toArray (spC sy P E) (okC sy) (FrameKeep.ctlI sy) (fbOf P) (fbOf P) [] SideRange.wLim 1000000000
    { P := { X } }).1.P

/-- **The walk's table**, from the states at the scroll handler's call `starts` -/
def cCfg (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : SideRange.CfgR :=
  let S := FrameKeep.spotOf sy m0
  let G := FrameKeep.guardE sy m0
  let E := PipeEntryRule.envOf m0
  let key := keyC sy P S G
  let q := FrameKeep.tableOfKW key (searchC sy m0 P starts).X
  { E, ops := (aRows E).toArray, S, G, t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, W := SideRange.wLim,
    sp := spC sy P E, ok := okC sy }

/-- what the first walk asks at the scroll handler's call: the walk of this file succeeds -/
def atC (sy : Syms) (P : CP) (C : SideRange.CfgR) (B : AS) : Bool := walkC C (fbOf P) (FrameKeep.ctlI sy) (fun _ => true) FrameKeep.fuelK B

/-- the walk of the pause bit up to the cut, then the first walk to the scroll handler's call, then the walk of this file -/
def cfgPC (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) (P : CP) (C : SideRange.CfgR) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atC sy P C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check on the ROM**: the places, the walk of the pause bit up to the cut, from there the first walk of `AfterKeep` to the scroll handler's call, from
there the walk of this file to the frame's end -/
def check (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P1
  let C := cCfg sy m0 P P1.stops.toList
  (fbOf P).all (fun i => decide (i < 2048)) && CtrlKeep.ctrlCheck1 (cfgPC sy m0 v q C1 P C) &&
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atC sy P C) FrameKeep.fuelK) && tableOKC C (fbOf P) (FrameKeep.ctlI sy) (fun _ => true) FrameKeep.fuelK

/-! ## One frame -/

section Frame
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {m0 : Machine}

theorem fb_lt {P : CP} (h : (fbOf P).all (fun i => decide (i < 2048)) = true) : ∀ d ∈ fbOf P, d < 2048 := by
  intro d hd
  have := List.all_eq_true.1 h d hd
  simpa using this

/-- **One frame in control whose instructions after the scroll handler's call are `Good`**: if it comes to the player's routine (first at `n₀`), it comes to
the scroll handler's call at `kq` (first after `n₀`), and from there to its end each instruction meets `SideAcross.CastleRow` (at the castle's loop of rows the
row is at most 10). The frame starts in control, its instructions meet `CleanK` of `FrameKeep.guardE` and write neither the routine, nor the mode, nor the task
by its address. `hr` is the check on the ROM. -/
theorem castle_frame {v : UInt8} {P : CP} (hr : check sy m0 v P = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hG : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → Good P (trace m i n)) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      ∀ j, kq ≤ j → (trace m i j).frame = m.frame → SideAcross.CastleRow sy (trace m i j) := by
  simp only [check, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hl, hp1⟩, hp2⟩, hp3⟩ := hr
  have hfb := fb_lt hl
  have ha : P.ado < 2048 := hfb _ (by simp [fbOf])
  have hb : P.aob + 2 < 2048 := hfb _ (by simp [fbOf])
  have hcc : P.aol + 2 < 2048 := hfb _ (by simp [fbOf])
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp3
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp3
  generalize AfterKeep.q1Search sy m0 v cuts = P1 at hp1 hp2 hp3
  rcases CtrlKeep.cut_or_end2 (C := cfgPC sy m0 v q (AfterKeep.q1Cfg sy m0 v P1) P (cCfg sy m0 P P1.stops.toList))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P1) (FrameKeep.ctlI sy) sy.PlayerSubs (atC sy P (cCfg sy m0 P P1.stops.toList))
        FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P1) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    refine ⟨kq, hkq, hqq, hfq, hbq, fun j hj hfj => ?_⟩
    have hw1 : walkC (cCfg sy m0 P P1.stops.toList) (fbOf P) (FrameKeep.ctlI sy) (fun _ => true) FrameKeep.fuelK Bq = true := hatq
    obtain ⟨hall, _⟩ := okC_all (C := cCfg sy m0 P P1.stops.toList) (H := Good P) hfb (cov_spC ha hb hcc) hp3 rfl rfl hw1 hsq hfq hdq
      (fun j _ _ => hcl j) (fun j' hj' hfj' => hG kq j' (Nat.le_of_lt hkq) hj' hqq hfj') hx'
    obtain ⟨B', hsB, hok⟩ := hall j hj hfj
    exact okC_row hsB hok
  · exact absurd harr (hno n₀ hf0)

end Frame

end Smbrta.AreaCastle
