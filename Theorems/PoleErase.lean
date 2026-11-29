import Theorems.PoleCoin

/-!
# Above ground: no frame before the touch's frame reaches the coin's erase `ErACM`

The field `PoleJoin.Run.bKeep` asked, at the store of `ErACM` (the store that erases a coin or the axe from the block buffers, through a pointer), that it does
not write the block buffer's column `B`. Round 43 tried to prove it by following `B` and the height (`PoleUpd`); it failed: a side check at a height that gives
the row past the second buffer reads `B` itself, and the walk did not know enough to see that `B` holds no coin's tile there.

Here the store is not reached at all. `ErACM` runs only after the player's collision routine finds a coin's tile, or after his foot finds the axe's tile. The
walk of this file is the walk of `PoleCoin` with the guard of `FrameKeep` (it does not protect the screen buffers' control byte, so it does not use
`PoleJoin.Run.ctlR`, which needs `Run.bNoW`):

* right after the player's read of the collision routine (`X` = 0) and right after the read above a bumped block, the byte read is split into pieces that are
  not a coin's tile (`PoleCoin.pieceC`), when no coin's tile is there (`PoleCoin.CoinRead`); that comes from the coin's map of the frame's start (`ColMap` of
  `PoleCoin.Coin.Q`: no coin's tile in the block buffers), kept by every step (`BufAt`, the field `coinBuf`), and the field `readC` (a coin's tile read is in
  the block buffers), as in `PoleCoin`;
* a path stops at an instruction that writes the routine, the mode or the task by its address (`FrameKeep.Frames.noStore`): the axe's code writes the mode
  before it erases the axe;
* no state of the walk is at the store of `ErACM` (`eSt`).

So a frame before the touch's frame that starts with the coin's map keeps it, and none of its instructions is the store of `ErACM` (`frame_erase`,
`frames_erase`). With the map at control every such frame starts with it (`frames_eraseAll`). The walk's table comes from the search of `PoleCoin`
(`PoleCoin.cfgC` with the guard of `FrameKeep`), no part of the proof. There is no game data in this file. Page: `1-1/f-6-17-28-PoleErase.md`.
-/

namespace Smbrta.PoleErase

open TaintRun (AS Env Sim AB aRows AM)
open PipeTransitionAll (go)
open PipeEntryRule (trace nxt frame_trace)
open PipeWrites (Guard FrameStart knownOf)
open FrameKeep (CfgK coverK kstep startK fuelK CleanK storesTo)
open PoleTileWalk (ColMap BufAt okSK)
open PoleCoin (Coin ReadC CoinRead preC pairC PlacesOK placesOK cfgC)

/-! ## The place and the walk -/

/-- **The store of `ErACM`**: its first `STA (zp),Y` -/
def eStOf (sy : Syms) (m0 : Machine) : UInt16 := PipeEntryRule.findOp m0 sy.ErACM 0x91 16

/-- **Where the field `PoleJoin.Run.bKeep` is still asked at the store of `ErACM`**, at the instruction `k` of the frame of `M` with the input `i`: up to the
frame's first store of the routine, the mode or the task by its address (that store included), at the store of `ErACM`, the frame does not start with the coin's
map (no coin's tile in the block buffers). Round 44 asked it so on the frames before the touch's frame only; round 45 asks it so on the touch's frame too, up to
its first such store. Where the frame starts with the map no instruction up to that store is at the store of `ErACM` (`frames_erase_pre`) -/
def Asked (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) (k : Nat) : Prop :=
  (∀ j, j ≤ k → FrameKeep.CtlStore sy (trace M i j) = false) → (trace M i k).pc = eStOf sy m0 → ¬ ColMap (PoleCoin.coinOf sy m0).Q M

/-- away from `Asked`: up to the frame's first store of the routine, the mode or the task by its address, at the store of `ErACM`, on a frame that starts with
the map -/
theorem of_not_asked {sy : Syms} {m0 : Machine} {M : Machine} {i : UInt8} {k : Nat} (h : ¬ Asked sy m0 M i k) :
    (∀ j, j ≤ k → FrameKeep.CtlStore sy (trace M i j) = false) ∧ (trace M i k).pc = eStOf sy m0 ∧ ColMap (PoleCoin.coinOf sy m0).Q M := by
  refine ⟨?_, ?_, ?_⟩
  · cases Classical.em (∀ j, j ≤ k → FrameKeep.CtlStore sy (trace M i j) = false) with
    | inl e => exact e
    | inr e => exact absurd (fun h1 => absurd h1 e) h
  · cases Classical.em ((trace M i k).pc = eStOf sy m0) with
    | inl e => exact e
    | inr e => exact absurd (fun _ h2 => absurd h2 e) h
  · cases Classical.em (ColMap (PoleCoin.coinOf sy m0).Q M) with
    | inl e => exact e
    | inr e => exact absurd (fun _ _ => e) h

/-- **The walk**: `PoleCoin.walkC` without the test of the control byte, and with the test that the state is not at the store `e` -/
def walkE (C : CfgK) (K : Coin) (e : UInt16) (l : List Nat) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => storesTo l C.E.prg C.E.mask A.pc || (preC C K A).all fun A₁ => A₁.pc != e && okSK C.E K.Q A₁ && (kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B => pairC K A₁ B && (if B.k == A.k then (C.cut.get! B.pc.toNat != 0 && coverK C B) || walkE C K e l n B else B.k == A.k + 1)

/-- **The check**: the facts of the places (those of `PoleCoin`), and the walk from every state of the table and from the two states of a frame's start -/
def eCheckW (S : FrameKeep.Spot) (G : Guard) (E : Env) (K : Coin) (e : UInt16) (l : List Nat) : Bool :=
  let C := cfgC S G E K l
  placesOK K E G && C.t.all (walkE C K e l fuelK) && walkE C K e l fuelK (startK G [] false) && walkE C K e l fuelK (startK G [] true)

/-- **The check on the ROM**, with the guard of `FrameKeep` -/
def eCheck (sy : Syms) (m0 : Machine) : Bool :=
  eCheckW (FrameKeep.spotOf sy m0) (FrameKeep.guardK sy m0) (PipeEntryRule.envOf m0) (PoleCoin.coinOf sy m0) (eStOf sy m0) (FrameKeep.ctlI sy)

/-! ## One step -/

section
variable {C : CfgK} {K : Coin} {e : UInt16} {l : List Nat} {Fu : Nat} {F : Nat × UInt8}

/-- `A` covers `m`, and a walk from `A` succeeds -/
def LiveE (C : CfgK) (K : Coin) (e : UInt16) (l : List Nat) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop := Sim C.E F A m ∧ ∃ n, walkE C K e l n A = true

theorem cover_liveE (ht : C.t.all (walkE C K e l Fu) = true) (hkl : C.kl = C.t.map knownOf) {B : AS} {m : Machine} (hs : Sim C.E F B m) (h : coverK C B = true) :
    ∃ D, LiveE C K e l F D m ∧ D.k = B.k := by
  unfold coverK at h
  obtain ⟨i, _, h2⟩ := List.any_eq_true.1 h
  split at h2
  · rename_i D l' e1 e2
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e1
    have hl : l' = knownOf D := by
      rw [hkl] at e2
      rw [Array.getElem?_map, e1] at e2
      exact (Option.some.inj e2).symm
    rw [hl] at h2
    have hle := PipeWrites.leK_le h2
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    exact ⟨D, ⟨TaintRun.sim_le hle hs, Fu, hall⟩, (PipeWrites.le_k hle).symm⟩
  · cases h2

/-- **One step from a live state**: the machine is not at the store `e`, the map holds after the step, and the next live state (with the read's fact) or the
frame's end -/
theorem live_stepE (hP : PlacesOK K C.E C.G) (ht : C.t.all (walkE C K e l Fu) = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray)
    (hT : 2 ≤ F.2.toNat) {A : AS} {m : Machine} (hl : LiveE C K e l F A m) (hh : CleanK C.G C.S.store m) (hx : storesTo l m.prg m.prgMask m.pc = false)
    (hb : BufAt K.Q m) (hrd : ReadC K m) (hm : ColMap K.Q m) (hr : CoinRead K m) :
    m.pc ≠ e ∧ ColMap K.Q (go step m).2 ∧
    ((∃ A', LiveE C K e l F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ CoinRead K (go step m).2) ∨ (go step m).2.frame = m.frame + 1) := by
  obtain ⟨hs, n, hw⟩ := hl
  cases n with
  | zero => simp [walkE] at hw
  | succ n =>
    have hx' : storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    obtain ⟨A₁, hA, hs1, hk1⟩ := PoleCoin.cov_preC hP.cover hh hs hr
    obtain ⟨r, hr1, hB⟩ := FrameKeep.s_kstep hops hT hh hs1
    simp only [walkE, hx', Bool.false_or, List.all_eq_true] at hw
    have hw1 := hw A₁ hA
    simp only [Bool.and_eq_true, List.all_eq_true] at hw1
    obtain ⟨⟨hpe, hok⟩, hw1⟩ := hw1
    have hw2 := hw1 r hr1
    have hne : m.pc ≠ e := by
      rw [hs1.pc]
      simpa only [bne_iff_ne, ne_eq] using hpe
    refine ⟨hne, PoleTileWalk.colMap_stepQ hs1 hok hb hm, ?_⟩
    cases r with
    | none => simp at hw2
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      dsimp only at hw2
      simp only [Bool.and_eq_true] at hw2
      obtain ⟨hpair, hw3⟩ := hw2
      rcases h2 with ⟨k1, k2, _⟩ | ⟨_, k2⟩
      · left
        rw [hk1] at k1
        rw [if_pos (by simp [k1])] at hw3
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hw3
        have hcr := PoleCoin.coinRead_after hP hs1 h1 hpair hm hrd
        rcases hw3 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hk⟩ := cover_liveE ht hkl h1 h3
          exact ⟨D, hD, by rw [hk, k1], k2, hcr⟩
        · exact ⟨B, ⟨h1, n, h3⟩, k1, k2, hcr⟩
      · right
        exact k2

/-- **One frame from a walk**: from a live state at the frame's start with the map, while each instruction of the frame meets `CleanK`, does not write a byte
of `l` by its address, and meets `BufAt` and `ReadC`, the map holds at the frame's end and no instruction of the frame is at the store `e` -/
theorem frame_of_walkE (hP : PlacesOK K C.E C.G) (ht : C.t.all (walkE C K e l Fu) = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray)
    (hT : 2 ≤ F.2.toNat) (hp : C.E.pad = AB.top) {S : AS} {m : Machine} {i : UInt8} (hw : walkE C K e l Fu S = true) (hs : Sim C.E F S m)
    (hr0 : CoinRead K m)
    (hk : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j))
    (hx : ∀ j, storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false)
    (hb : ∀ j, BufAt K.Q (trace m i j)) (hrd : ∀ j, ReadC K (trace m i j)) (hm : ColMap K.Q m) :
    ColMap K.Q (PipeTransition.frame m i) ∧ ∀ j, (trace m i j).frame = m.frame → (trace m i j).pc ≠ e := by
  have hs0 : Sim C.E F S { m with pad := smbToPad i } := { hs with pad := by rw [hp]; exact TaintRun.mem_top _ }
  have key : ∀ j, ColMap K.Q (trace m i j) ∧
      ((∃ A, LiveE C K e l F A (trace m i j) ∧ (trace m i j).frame = m.frame ∧ CoinRead K (trace m i j)) ∨ (trace m i j).frame = m.frame + 1) := by
    intro j
    induction j with
    | zero => exact ⟨hm, Or.inl ⟨S, ⟨hs0, Fu, hw⟩, rfl, hr0⟩⟩
    | succ j ih =>
      have e' : trace m i (j + 1) = nxt (m.frame + 1) (trace m i j) := rfl
      obtain ⟨hmj, ih⟩ := ih
      rcases ih with ⟨A, h1, h3, hcr⟩ | h1
      · have hh := h1.1.halted
        have hc : ¬ (((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true) := by
          simp [h3, hh]
        have e2 : trace m i (j + 1) = (go step (trace m i j)).2 := by
          rw [e']
          simp only [nxt, if_neg hc]
        rw [e2]
        obtain ⟨_, a1, a2⟩ := live_stepE hP ht hkl hops hT h1 (hk j h3) (hx j) (hb j) (hrd j) hmj hcr
        refine ⟨a1, ?_⟩
        rcases a2 with ⟨A', b1, _, b3, b4⟩ | b1
        · exact Or.inl ⟨A', b1, by rw [b3, h3], b4⟩
        · exact Or.inr (by rw [b1, h3])
      · have hc : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by
          simp [h1]
        have e2 : trace m i (j + 1) = trace m i j := by
          rw [e']
          simp only [nxt, if_pos hc]
        rw [e2]
        exact ⟨hmj, Or.inr h1⟩
  refine ⟨by rw [frame_trace]; exact (key fuelPerFrame).1, ?_⟩
  intro j hfr
  obtain ⟨hmj, h⟩ := key j
  rcases h with ⟨A, h1, h3, hcr⟩ | h1
  · exact (live_stepE hP ht hkl hops hT h1 (hk j h3) (hx j) (hb j) (hrd j) hmj hcr).1
  · omega

/-- round 45: **the walk up to an instruction**, from the stores and the reads before it only: if no instruction before `d` writes a byte of `l` by its address
and each meets `BufAt` and `ReadC`, the map holds at `d`, and `d` is covered by a live state in the frame, or the frame has ended (the induction of
`frame_of_walkE`, with the hypotheses asked only before `d`) -/
theorem key_pre (hP : PlacesOK K C.E C.G) (ht : C.t.all (walkE C K e l Fu) = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray)
    (hT : 2 ≤ F.2.toNat) (hp : C.E.pad = AB.top) {S : AS} {m : Machine} {i : UInt8} (hw : walkE C K e l Fu S = true) (hs : Sim C.E F S m)
    (hr0 : CoinRead K m) (hk : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j)) (hm : ColMap K.Q m) :
    ∀ d, (∀ j, j < d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (∀ j, j < d → BufAt K.Q (trace m i j)) →
      (∀ j, j < d → ReadC K (trace m i j)) →
      ColMap K.Q (trace m i d) ∧
        ((∃ A, LiveE C K e l F A (trace m i d) ∧ (trace m i d).frame = m.frame ∧ CoinRead K (trace m i d)) ∨ (trace m i d).frame = m.frame + 1) := by
  have hs0 : Sim C.E F S { m with pad := smbToPad i } := { hs with pad := by rw [hp]; exact TaintRun.mem_top _ }
  intro d
  induction d with
  | zero => exact fun _ _ _ => ⟨hm, Or.inl ⟨S, ⟨hs0, Fu, hw⟩, rfl, hr0⟩⟩
  | succ j ih =>
    intro hx hb hrd
    have e' : trace m i (j + 1) = nxt (m.frame + 1) (trace m i j) := rfl
    obtain ⟨hmj, ih⟩ := ih (fun j' h => hx j' (by omega)) (fun j' h => hb j' (by omega)) (fun j' h => hrd j' (by omega))
    rcases ih with ⟨A, h1, h3, hcr⟩ | h1
    · have hh := h1.1.halted
      have hc : ¬ (((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true) := by
        simp [h3, hh]
      have e2 : trace m i (j + 1) = (go step (trace m i j)).2 := by
        rw [e']
        simp only [nxt, if_neg hc]
      rw [e2]
      obtain ⟨_, a1, a2⟩ := live_stepE hP ht hkl hops hT h1 (hk j h3) (hx j (by omega)) (hb j (by omega)) (hrd j (by omega)) hmj hcr
      refine ⟨a1, ?_⟩
      rcases a2 with ⟨A', b1, _, b3, b4⟩ | b1
      · exact Or.inl ⟨A', b1, by rw [b3, h3], b4⟩
      · exact Or.inr (by rw [b1, h3])
    · have hc : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by
        simp [h1]
      have e2 : trace m i (j + 1) = trace m i j := by
        rw [e']
        simp only [nxt, if_pos hc]
      rw [e2]
      exact ⟨hmj, Or.inr h1⟩

/-- round 45: **no instruction of the frame up to `d` is at the store `e`**, if no instruction up to `d` writes a byte of `l` by its address and each one up to
`d` meets `BufAt` and `ReadC` -/
theorem pc_pre (hP : PlacesOK K C.E C.G) (ht : C.t.all (walkE C K e l Fu) = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray)
    (hT : 2 ≤ F.2.toNat) (hp : C.E.pad = AB.top) {S : AS} {m : Machine} {i : UInt8} (hw : walkE C K e l Fu S = true) (hs : Sim C.E F S m)
    (hr0 : CoinRead K m) (hk : ∀ j, (trace m i j).frame = m.frame → CleanK C.G C.S.store (trace m i j)) (hm : ColMap K.Q m) :
    ∀ d, (∀ j, j ≤ d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (∀ j, j ≤ d → BufAt K.Q (trace m i j)) →
      (∀ j, j ≤ d → ReadC K (trace m i j)) → (trace m i d).frame = m.frame → (trace m i d).pc ≠ e := by
  intro d hx hb hrd hf
  obtain ⟨hmd, h⟩ := key_pre hP ht hkl hops hT hp hw hs hr0 hk hm d (fun j hj => hx j (by omega)) (fun j hj => hb j (by omega)) (fun j hj => hrd j (by omega))
  rcases h with ⟨A, h1, h3, hcr⟩ | h1
  · exact (live_stepE hP ht hkl hops hT h1 (hk d h3) (hx d (Nat.le_refl _)) (hb d (Nat.le_refl _)) (hrd d (Nat.le_refl _)) hmd hcr).1
  · omega

end

/-! ## One frame in control -/

section
variable {S : FrameKeep.Spot} {G : Guard} {E : Env} {K : Coin} {e : UInt16} {l : List Nat}

/-- what the check says -/
structure EraseOK (S : FrameKeep.Spot) (G : Guard) (E : Env) (K : Coin) (e : UInt16) (l : List Nat) : Prop where
  places : PlacesOK K E G
  table : (cfgC S G E K l).t.all (walkE (cfgC S G E K l) K e l fuelK) = true
  s0 : walkE (cfgC S G E K l) K e l fuelK (startK G [] false) = true
  s1 : walkE (cfgC S G E K l) K e l fuelK (startK G [] true) = true

theorem eraseOK_of_check (h : eCheckW S G E K e l = true) : EraseOK S G E K e l := by
  simp only [eCheckW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨PoleCoin.placesOK_spec h1, h2, h3, h4⟩

/-- **One frame in control**: a frame from `FrameStart` with the map, whose instructions meet `CleanK`, do not write a byte of `l` by their addresses, and meet
`BufAt` and `ReadC`, keeps the map, and none of its instructions is at the store `e` -/
theorem frame_erase (hc : eCheckW S G E K e l = true) (hE : E.pad = AB.top) {m : Machine} {i : UInt8} (h0 : FrameStart G E m)
    (hk : ∀ j, (trace m i j).frame = m.frame → CleanK G S.store (trace m i j)) (hx : ∀ j, storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false)
    (hb : ∀ j, BufAt K.Q (trace m i j)) (hrd : ∀ j, ReadC K (trace m i j)) (hm : ColMap K.Q m) :
    ColMap K.Q (PipeTransition.frame m i) ∧ ∀ j, (trace m i j).frame = m.frame → (trace m i j).pc ≠ e := by
  have hC := eraseOK_of_check hc
  obtain ⟨b, hs⟩ := FrameKeep.sim_startK (W := []) hE h0 (fun _ h => by cases h)
  have hw0 : walkE (cfgC S G E K l) K e l fuelK (startK G [] b) = true := by
    cases b with
    | false => exact hC.s0
    | true => exact hC.s1
  have hr0 : CoinRead K m := by
    intro hpc
    rcases hpc with ⟨h, _⟩ | h
    · rw [h0.pc] at h
      exact absurd h hC.places.idleR
    · rw [h0.pc] at h
      exact absurd h hC.places.idleT
  exact frame_of_walkE (C := cfgC S G E K l) (F := (m.frame, 2)) hC.places hC.table rfl rfl (show 2 ≤ (2 : UInt8).toNat by decide) hE hw0 hs hr0 hk hx hb hrd hm

/-- round 45: **one frame in control, up to an instruction**: a frame from `FrameStart` with the map, whose instructions meet `CleanK`, reaches the store `e` at
no instruction `d` up to which no instruction writes a byte of `l` by its address and each one meets `BufAt` and `ReadC` -/
theorem frame_erase_pre (hc : eCheckW S G E K e l = true) (hE : E.pad = AB.top) {m : Machine} {i : UInt8} (h0 : FrameStart G E m)
    (hk : ∀ j, (trace m i j).frame = m.frame → CleanK G S.store (trace m i j)) (hm : ColMap K.Q m) :
    ∀ d, (∀ j, j ≤ d → storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) → (∀ j, j ≤ d → BufAt K.Q (trace m i j)) →
      (∀ j, j ≤ d → ReadC K (trace m i j)) → (trace m i d).frame = m.frame → (trace m i d).pc ≠ e := by
  have hC := eraseOK_of_check hc
  obtain ⟨b, hs⟩ := FrameKeep.sim_startK (W := []) hE h0 (fun _ h => by cases h)
  have hw0 : walkE (cfgC S G E K l) K e l fuelK (startK G [] b) = true := by
    cases b with
    | false => exact hC.s0
    | true => exact hC.s1
  have hr0 : CoinRead K m := by
    intro hpc
    rcases hpc with ⟨h, _⟩ | h
    · rw [h0.pc] at h
      exact absurd h hC.places.idleR
    · rw [h0.pc] at h
      exact absurd h hC.places.idleT
  exact pc_pre (C := cfgC S G E K l) (F := (m.frame, 2)) hC.places hC.table rfl rfl (show 2 ≤ (2 : UInt8).toNat by decide) hE hw0 hs hr0 hk hm

end

/-! ## The frames before the touch's frame -/

/-- the start of a frame for the guard of `FrameKeep` -/
theorem start_E {sy : Syms} {m0 : Machine} {m : Machine} (h : FrameKeep.StartK sy m0 m) : FrameStart (FrameKeep.guardK sy m0) (PipeEntryRule.envOf m0) m :=
  ⟨h.pc, h.s, h.dot, h.ctrl, h.s0, h.strobe, h.halted, h.trk, h.prg, h.mask, h.size, h.known⟩

/-- **A frame before the touch's frame that starts with the coin's map keeps it, and none of its instructions is the store of `ErACM`**: from the walk of
`FrameKeep` (`hcK`: every frame starts in control), the walk of this file (`hcE`), the field `keep.cleanE`, and on each instruction of the frame `BufAt` and
`ReadC` (the fields `coinBuf` and `readC`) -/
theorem frames_erase {sy : Syms} {m0 : Machine} {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true)
    (hcE : eCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    {n : Nat} (hn : n + 1 < Fr.ix g)
    (hb : ∀ k, BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ k, ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hm : ColMap (PoleCoin.coinOf sy m0).Q (Fr.all n)) :
    ColMap (PoleCoin.coinOf sy m0).Q (PipeTransition.frame (Fr.all n) (Fr.inp n)) ∧
      ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ eStOf sy m0 := by
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n (by omega)
  exact frame_erase hcE rfl (start_E a1) (fun j _ => Fr.clean n (by omega) j) (Fr.noStore n hn) hb hrd hm

/-- **With the coin's map at control, every frame before the touch's frame starts with it, and none of its instructions is the store of `ErACM`** -/
theorem frames_eraseAll {sy : Syms} {m0 : Machine} {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true)
    (hcE : eCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hm0 : ColMap (PoleCoin.coinOf sy m0).Q (seq 0))
    (hb : ∀ n, n + 1 < Fr.ix g → ∀ k, BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n + 1 < Fr.ix g → ∀ k, ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n + 1 < Fr.ix g → ColMap (PoleCoin.coinOf sy m0).Q (Fr.all n) ∧
      ∀ k, (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame → (trace (Fr.all n) (Fr.inp n) k).pc ≠ eStOf sy m0 := by
  have e0 : seq 0 = Fr.all 0 := by rw [Fr.at_ix 0 (Nat.zero_le _), Fr.ix0]
  have maps : ∀ n, n + 1 < Fr.ix g → ColMap (PoleCoin.coinOf sy m0).Q (Fr.all n) := by
    intro n
    induction n with
    | zero => exact fun _ => e0 ▸ hm0
    | succ i ih =>
      intro hi
      rw [Fr.next i]
      exact (frames_erase hcK hcE Fr hs0 h0 (by omega) (hb i (by omega)) (hrd i (by omega)) (ih (by omega))).1
  intro n hn
  exact ⟨maps n hn, (frames_erase hcK hcE Fr hs0 h0 hn (hb n hn) (hrd n hn) (maps n hn)).2⟩

/-- round 45: **a frame up to the touch's frame that starts with the coin's map reaches the store of `ErACM` at no instruction up to the frame's first store of the
routine, the mode or the task by its address**: from the walk of `FrameKeep` (`hcK`), the walk of this file (`hcE`), the field `keep.cleanE`, and `BufAt` and
`ReadC` on each instruction up to that store (on the route the fields `coinBuf` and `readC`, which round 45 asks on the touch's frame too, up to that store) -/
theorem frames_erase_pre {sy : Syms} {m0 : Machine} {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true)
    (hcE : eCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    {n : Nat} (hn : n < Fr.ix g)
    (hb : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k))
    (hm : ColMap (PoleCoin.coinOf sy m0).Q (Fr.all n)) :
    ∀ k, (∀ j, j ≤ k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame →
      (trace (Fr.all n) (Fr.inp n) k).pc ≠ eStOf sy m0 := by
  obtain ⟨a1, _⟩ := Fr.all_start hcK hs0 h0 n hn
  intro k hx hf
  exact frame_erase_pre hcE rfl (start_E a1) (fun j _ => Fr.clean n hn j) hm k hx
    (fun j hj => hb j (fun j' hj' => hx j' (by omega))) (fun j hj => hrd j (fun j' hj' => hx j' (by omega))) hf

/-- round 45: **with the coin's map at control, every frame up to the touch's frame starts with it, and none reaches the store of `ErACM` up to its first store of
the routine, the mode or the task by its address**: the frames before the touch's frame by `frames_eraseAll` (they have no such store: `Frames.noStore`), the
touch's frame by `frames_erase_pre`. `hb` and `hrd` are asked up to each frame's first such store -/
theorem frames_eraseTo {sy : Syms} {m0 : Machine} {Sr : FrameKeep.RealRun} {a g : Nat} {seq : Nat → Machine} (hcK : FrameKeep.keepCheckOf sy m0 = true)
    (hcE : eCheck sy m0 = true) (Fr : FrameKeep.Frames sy m0 Sr a g seq) (hs0 : FrameKeep.StartK sy m0 (seq 0)) (h0 : FrameKeep.Watched (FrameKeep.watchOf sy) (seq 0))
    (hm0 : ColMap (PoleCoin.coinOf sy m0).Q (seq 0))
    (hb : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      BufAt (PoleCoin.coinOf sy m0).Q (trace (Fr.all n) (Fr.inp n) k))
    (hrd : ∀ n, n < Fr.ix g → ∀ k, (∀ j, j < k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) →
      ReadC (PoleCoin.coinOf sy m0) (trace (Fr.all n) (Fr.inp n) k)) :
    ∀ n, n < Fr.ix g → ColMap (PoleCoin.coinOf sy m0).Q (Fr.all n) ∧
      ∀ k, (∀ j, j ≤ k → FrameKeep.CtlStore sy (trace (Fr.all n) (Fr.inp n) j) = false) → (trace (Fr.all n) (Fr.inp n) k).frame = (Fr.all n).frame →
        (trace (Fr.all n) (Fr.inp n) k).pc ≠ eStOf sy m0 := by
  have e0 : seq 0 = Fr.all 0 := by rw [Fr.at_ix 0 (Nat.zero_le _), Fr.ix0]
  have early := frames_eraseAll hcK hcE Fr hs0 h0 hm0 (fun n hn k => hb n (by omega) k (fun j _ => Fr.noStore n hn j))
    (fun n hn k => hrd n (by omega) k (fun j _ => Fr.noStore n hn j))
  have maps : ∀ n, n < Fr.ix g → ColMap (PoleCoin.coinOf sy m0).Q (Fr.all n) := by
    intro n hn
    cases n with
    | zero => exact e0 ▸ hm0
    | succ i =>
      rw [Fr.next i]
      exact (frames_erase hcK hcE Fr hs0 h0 hn (fun k => hb i (by omega) k (fun j _ => Fr.noStore i hn j))
        (fun k => hrd i (by omega) k (fun j _ => Fr.noStore i hn j)) (early i hn).1).1
  intro n hn
  exact ⟨maps n hn, frames_erase_pre hcK hcE Fr hs0 h0 hn (hb n hn) (hrd n hn) (maps n hn)⟩

end Smbrta.PoleErase
