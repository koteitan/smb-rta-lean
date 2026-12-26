import Theorems.AirMove

/-! # A frame in the air from the speed 0, with any stored speed (round 49)

`A` is the air threshold (`AirFastSpeed`). `AirMove` follows a frame in the air (or with a jump that starts) from `SlowAt`: the stored speed and `|v|` below `A`.
Here the frame starts with the speed `v = 0` and any stored speed `s`, as at a takeoff from a stand where a side has stopped him (the stored speed is then stale).

* With Left or Right, `X_Physics` sets caps and an adder from the ROM's tables (the walk of `frameCaseOK`, with the stored speed free), and `ImposeFriction` from
  `v = 0` with any such caps ends with `|v| ≤ A − 1` and the stored speed `|v|` (`fricZeroCheck`).
* With neither, nothing writes the speed or the stored speed: `v` stays 0 (the walk of `caseOK`).

So at the mover, and at the end of the move, `|v| ≤ A − 1`, and the stored speed is at most `A − 1` or `v = 0` (`air_c4Z`, `air_pathAZ`, `air_pathBZ`).

There is no game data in this file. Page: `1-1/c-7-8-15-TakeZero.md`.
-/

namespace Smbrta.FrameModel

open Potential (HS HIn hstep hstepN norm)
open TopSpeed (absB)
open TaintRun (AB bt)

section takeZero
variable {sy : Syms} {E : Rom}

/-- **`ImposeFriction` from the speed 0 with the caps of the tables**: for every right cap and left cap of the ROM's tables, every fraction, adder, side and each value
of the two low bits of the collision bits, it ends with `|v| ≤ A − 1` and the stored speed `|v|` -/
def fricZeroCheck (sy : Syms) (m0 : Machine) : Bool :=
  (maxRs sy m0).all fun mr => (maxLs sy m0).all fun ml => TopSpeed.bytes.all fun f => (adders sy m0).all fun p => [(1 : UInt8), 2, 3].all fun lr =>
    [(0 : UInt8), 1, 2, 3].all fun cc =>
      (let r := runSub (pokeL m0 (fricL sy 0 f p.1 p.2 mr ml cc)) sy.ImposeFriction lr 0 0
       decide ((sbyte (r.ram.get! (I sy.Player_X_Speed))).natAbs + 1 ≤ sy.AirFastSpeed.toNat) &&
         r.ram.get! (I sy.Player_XSpeedAbsolute) == absB (r.ram.get! (I sy.Player_X_Speed)))

theorem fricZeroCheck_spec {m0 : Machine} (h : fricZeroCheck sy m0 = true) {f lo hi mr ml lr cc : UInt8} (h1 : mr ∈ maxRs sy m0) (h2 : ml ∈ maxLs sy m0)
    (hp : (lo, hi) ∈ adders sy m0) (hlr : lr ∈ [(1 : UInt8), 2, 3]) (hcc : cc ∈ [(0 : UInt8), 1, 2, 3]) :
    (sbyte ((runSub (pokeL m0 (fricL sy 0 f lo hi mr ml cc)) sy.ImposeFriction lr 0 0).ram.get! (I sy.Player_X_Speed))).natAbs + 1 ≤
        sy.AirFastSpeed.toNat ∧
      (runSub (pokeL m0 (fricL sy 0 f lo hi mr ml cc)) sy.ImposeFriction lr 0 0).ram.get! (I sy.Player_XSpeedAbsolute) =
        absB ((runSub (pokeL m0 (fricL sy 0 f lo hi mr ml cc)) sy.ImposeFriction lr 0 0).ram.get! (I sy.Player_X_Speed)) := by
  simp only [fricZeroCheck, List.all_eq_true] at h
  have e := h mr h1 ml h2 f (Potential.mem_bytes f) (lo, hi) hp lr hlr cc hcc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  exact e

/-- **`ImposeFriction` from the speed 0, on a real machine**, from its cut to the mover, with caps and an adder of the tables: `|v| ≤ A − 1`, and the stored speed
is `|v|` (as `fric_cap`, with `v = 0` in place of `|v| ≤ A − 1` and the tables' caps in place of the air caps) -/
theorem fric_zero {m0 : Machine} {c3 c4 : Cut} {r3 : UInt16} {lr cc : UInt8} {R : Machine} {mr ml lo hi : UInt8}
    (hb : GoodH (Rom.of m0) m0) (hchk : fricZeroCheck sy m0 = true) (hnd : nodupB (fricIdx sy) = true)
    (hv : R.ram.get! (I sy.Player_X_Speed) = 0)
    (h1 : leafAll (Rom.of m0) m0.s sy.ImposeFriction r3 (Tag.kn lr lr) (tagsFrC sy cc) [(I sy.Player_X_Speed, .eq), (I sy.Player_XSpeedAbsolute, .eq)]
      (watchFr sy c3) = true)
    (h2 : pieceOK (Rom.of m0) (afterLeaf c3 r3) c4 (watchM sy) fuelS = true) (hra : c3.ra = some lr) (hpc : c3.pc = sy.ImposeFriction)
    (hlr : lr ∈ [(1 : UInt8), 2, 3]) (hA : At (Rom.of m0) c3 R) (hK3 : ∀ p ∈ c3.K, p.1 < 2048)
    (e1 : R.ram.get! (I sy.MaximumRightSpeed) = mr) (e2 : R.ram.get! (I sy.MaximumLeftSpeed) = ml)
    (e3 : R.ram.get! (I sy.FrictionAdderLow) = lo) (e4 : R.ram.get! (I sy.FrictionAdderHigh) = hi)
    (m1 : mr ∈ maxRs sy m0) (m2 : ml ∈ maxLs sy m0) (m3 : (lo, hi) ∈ adders sy m0)
    (hcc : cc ∈ [(0 : UInt8), 1, 2, 3]) (hcb : R.ram.get! (I sy.Player_CollisionBits) &&& 3 = cc) :
    ∃ k, At (Rom.of m0) c4 (stepN k R) ∧ (sbyte ((stepN k R).ram.get! (I sy.Player_X_Speed))).natAbs + 1 ≤ sy.AirFastSpeed.toNat ∧
      (stepN k R).ram.get! (I sy.Player_XSpeedAbsolute) = absB ((stepN k R).ram.get! (I sy.Player_X_Speed)) ∧ Same3 sy (stepN k R) R ∧
      InFrameN (Rom.of m0) R k := by
  generalize hf0 : R.ram.get! (I sy.Player_X_MoveForce) = f
  have hH := pokeL_good (fricL sy 0 f lo hi mr ml cc) hb
  have hHs : (pokeL m0 (fricL sy 0 f lo hi mr ml cc)).s = m0.s := pokeL_s _ _
  have hget : ∀ q ∈ fricL sy 0 f lo hi mr ml cc, (pokeL m0 (fricL sy 0 f lo hi mr ml cc)).ram.get! (I q.1) = q.2 :=
    pokeL_get _ _ hb hnd
  have hrel : ∀ p ∈ tagsFrC sy cc, p.2.R (R.ram.get! p.1) ((pokeL m0 (fricL sy 0 f lo hi mr ml cc)).ram.get! p.1) := by
    intro p hp
    simp only [tagsFrC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show _ = _
      rw [hget (sy.Player_X_Speed, 0) (by simp [fricL])]
      exact hv
    · show _ = _
      rw [hget (sy.Player_X_MoveForce, f) (by simp [fricL])]
      exact hf0
    · show _ = _
      rw [hget (sy.FrictionAdderLow, lo) (by simp [fricL])]
      exact e3
    · show _ = _
      rw [hget (sy.FrictionAdderHigh, hi) (by simp [fricL])]
      exact e4
    · show _ = _
      rw [hget (sy.MaximumRightSpeed, mr) (by simp [fricL])]
      exact e1
    · show _ = _
      rw [hget (sy.MaximumLeftSpeed, ml) (by simp [fricL])]
      exact e2
    · refine ⟨?_, ?_⟩
      · show R.ram.get! (I sy.Player_CollisionBits) &&& 3 = cc &&& 3
        rw [hcb, and3_self hcc]
      · show (pokeL m0 (fricL sy 0 f lo hi mr ml cc)).ram.get! (I sy.Player_CollisionBits) &&& 0xFF = cc &&& 0xFF
        rw [hget (sy.Player_CollisionBits, cc) (by simp [fricL])]
  have hae : R.a = lr := hA.ra lr hra
  obtain ⟨k1, _, g1, p1, s1, o1, w1, _, _, _, C1⟩ := leaf_app h1 hA.good (by rw [hA.pc, hpc]) (by rw [hae]; exact Tag.R_kn _ _) hH hHs hrel
  have hAf := at_after (r := r3) hA g1 p1 s1 (fun p hp => w1 _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)) (hK3 p hp))
  obtain ⟨k2, _, A2, W2, _, C2⟩ := piece_spec h2 hAf
  have e : stepN (k1 + k2) R = stepN k2 (stepN k1 R) := stepN_add _ _ _
  have oV : (stepN k1 R).ram.get! (I sy.Player_X_Speed) =
      (runSub (pokeL m0 (fricL sy 0 f lo hi mr ml cc)) sy.ImposeFriction lr 0 0).ram.get! (I sy.Player_X_Speed) :=
    o1 (I sy.Player_X_Speed, .eq) (by simp)
  have oA : (stepN k1 R).ram.get! (I sy.Player_XSpeedAbsolute) =
      (runSub (pokeL m0 (fricL sy 0 f lo hi mr ml cc)) sy.ImposeFriction lr 0 0).ram.get! (I sy.Player_XSpeedAbsolute) :=
    o1 (I sy.Player_XSpeedAbsolute, .eq) (by simp)
  have w1' : ∀ i, i ∈ [I sy.Player_X_Position, I sy.Player_PageLoc, I sy.SprObject_X_MoveForce] → (stepN k1 R).ram.get! i = R.ram.get! i := by
    intro i hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl
    · exact w1 _ (by simp [watchFr]) (I_lt _)
    · exact w1 _ (by simp [watchFr]) (I_lt _)
    · exact w1 _ (by simp [watchFr]) (I_lt _)
  obtain ⟨q1, q2⟩ := fricZeroCheck_spec (f := f) hchk m1 m2 m3 hlr hcc
  refine ⟨k1 + k2, by rw [e]; exact A2, ?_, ?_, ?_, InFrameN.add C1 C2⟩
  · rw [e, W2 _ (by simp [watchM]) (I_lt _), oV]
    exact q1
  · rw [e, W2 _ (by simp [watchM]) (I_lt _), W2 _ (by simp [watchM]) (I_lt _), oV, oA]
    exact q2
  · rw [e]
    refine ⟨?_, ?_, ?_⟩
    · rw [W2 _ (by simp [watchM]) (I_lt _), w1' _ (by simp)]
    · rw [W2 _ (by simp [watchM]) (I_lt _), w1' _ (by simp)]
    · rw [W2 _ (by simp [watchM]) (I_lt _), w1' _ (by simp)]

/-- **From the player's routine to the mover, in the air from the speed 0** (as `air_c4`, with `v = 0` and any stored speed in place of `SlowAt`): at the mover
`|v| ≤ A − 1`, the stored speed is at most `A − 1` or `v = 0`, and the position is that of the player's routine. With Left or Right `X_Physics` sets caps and an
adder of the tables (the walk of `frameCaseOK`) and `ImposeFriction` from `v = 0` ends with `|v| ≤ A − 1` and stores `|v|` (`fric_zero`); with neither the speed
and the stored speed stay -/
theorem air_c4Z {m0 : Machine} {S : UInt8} {R : Machine} (hb : GoodH (Rom.of m0) m0) (hF : ModelFacts sy m0 S) (hX : AirFacts sy m0 S)
    (hZ : fricZeroCheck sy m0 = true) (h : VertAir.AtV sy (Rom.of m0) S R) (hst : stOf (caseOf sy R).n ≠ 0)
    (hv : R.ram.get! (I sy.Player_X_Speed) = 0) :
    ∃ k, At (Rom.of m0) (planOf sy m0 S (caseOf sy R)).c4 (stepN k R) ∧
      (sbyte ((stepN k R).ram.get! (I sy.Player_X_Speed))).natAbs + 1 ≤ sy.AirFastSpeed.toNat ∧
      (((stepN k R).ram.get! (I sy.Player_XSpeedAbsolute)).toNat + 1 ≤ sy.AirFastSpeed.toNat ∨ (stepN k R).ram.get! (I sy.Player_X_Speed) = 0) ∧
      Same3 sy (stepN k R) R ∧ InFrameN (Rom.of m0) R k := by
  have hmem := caseOf_memV h
  have hA0 := at_startV h
  obtain ⟨hc, hc2⟩ := hF.cases _ hmem
  obtain ⟨_, hp2⟩ := hX.cases _ hmem
  generalize hcc : caseOf sy R = c at hmem hA0 hc hc2 hp2 hst ⊢
  have hfr := fun (hl : airLR c = true) {cc : UInt8} (hcc3 : cc ∈ [(0 : UInt8), 1, 2, 3]) => fricAirOK_spec hp2 hl hcc3
  simp only [caseOK, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [frameCaseOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hc2
  generalize planOf sy m0 S c = P at hc hc2 hfr ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, a9⟩, _⟩, _⟩ := hc
  obtain ⟨⟨⟨_, x1⟩, _⟩, _⟩ := hc2
  obtain ⟨k1, _, A1, W1, _, C1⟩ := piece_spec a1 hA0
  generalize hR1 : stepN k1 R = R1 at A1 W1
  have wG : ∀ j ∈ I sy.RunningTimer :: I sy.SavedJoypadBits :: watchH sy, j < 2048 → R1.ram.get! j = R.ram.get! j := W1
  obtain ⟨k2, _, _, A2, W2, _, cg, L2, C2⟩ :=
    piece_specX (c' := afterLeaf P.c1 P.r1) (watch := I sy.SavedJoypadBits :: watchH sy) (extra := capsGood sy m0) x1 A1
  generalize hR2 : stepN k2 R1 = R2 at A2 W2 L2
  have hk : ∀ j ∈ watchH sy, j < 2048 → R2.ram.get! j = R.ram.get! j := fun j hj hl' => by
    rw [W2 j (List.mem_cons_of_mem _ hj) hl', wG j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)) hl']
  simp only [if_neg hst] at a9
  by_cases hl : (lrOf c.n != 0) = true
  · -- in the air, with Left or Right: caps of the tables
    have hal : airLR c = true := by
      simp only [airLR, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hst, by simpa using hl⟩
    obtain ⟨mr, ml, lo, hi, c1e, c2e, c3e, c4e, m1, m2, m3⟩ := capsGood_spec cg L2
    rw [if_pos hl] at a9
    simp only [Bool.and_eq_true] at a9
    obtain ⟨g, fc⟩ := a9
    simp only [fricOK, Bool.and_eq_true, beq_iff_eq] at fc
    obtain ⟨⟨⟨d1, d2⟩, _⟩, d4⟩ := fc
    obtain ⟨k3, _, A3, W3, B3, C3⟩ := piece_spec g A2
    generalize hR3 : stepN k3 R2 = R3 at A3 W3
    have hCaps : ∀ j ∈ capsL sy, R3.ram.get! j = R2.ram.get! j := fun j hj => by
      have hl' : j < 2048 := by
        simp only [capsL, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> exact I_lt _
      exact W3 j (List.mem_cons_of_mem _ (List.mem_append_right _ hj)) hl'
    have e1 : R3.ram.get! (I sy.Player_X_Speed) = R.ram.get! (I sy.Player_X_Speed) := by
      rw [W3 _ (by simp [watchA, watchH]) (I_lt _), hk _ (by simp [watchH]) (I_lt _)]
    have hpos : Same3 sy R3 R := by
      refine ⟨?_, ?_, ?_⟩
      · rw [W3 _ (by simp [watchA, watchH]) (I_lt _), hk _ (by simp [watchH]) (I_lt _)]
      · rw [W3 _ (by simp [watchA, watchH]) (I_lt _), hk _ (by simp [watchH]) (I_lt _)]
      · rw [W3 _ (by simp [watchA, watchH]) (I_lt _), hk _ (by simp [watchH]) (I_lt _)]
    have hne : lrOf c.n ≠ 0 := by simpa using hl
    have hlr3 : lrOf c.n ∈ [(1 : UInt8), 2, 3] := by
      have h4 := lrOf_mem c.n
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4 ⊢
      rcases h4 with h4 | h4 | h4 | h4
      · exact absurd h4 hne
      · exact Or.inl h4
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h4)
    have hcc3 := and3_mem (R3.ram.get! (I sy.Player_CollisionBits))
    obtain ⟨k6, A6, V6, S6, P6, C6⟩ := fric_zero hb hZ hF.fnd (by rw [e1]; exact hv) (hfr hal hcc3) d4 d1 d2 hlr3 A3 B3
      (by rw [hCaps _ (by simp [capsL])]; exact c1e) (by rw [hCaps _ (by simp [capsL])]; exact c2e) (by rw [hCaps _ (by simp [capsL])]; exact c3e)
      (by rw [hCaps _ (by simp [capsL])]; exact c4e) m1 m2 m3 hcc3 rfl
    have hfin : stepN (k1 + (k2 + (k3 + k6))) R = stepN k6 R3 := by
      rw [stepN_add, hR1, stepN_add, hR2, stepN_add, hR3]
    refine ⟨k1 + (k2 + (k3 + k6)), by rw [hfin]; exact A6, by rw [hfin]; exact V6, ?_, ?_, ?_⟩
    · left
      rw [hfin, S6, absB_toNat]
      exact V6
    · rw [hfin]
      obtain ⟨s1, s2, s3⟩ := P6
      obtain ⟨t1, t2, t3⟩ := hpos
      exact ⟨s1.trans t1, s2.trans t2, s3.trans t3⟩
    · exact InFrameN.add' C1 hR1 (InFrameN.add' C2 hR2 (InFrameN.add' C3 hR3 C6))
  · -- in the air, with neither: the speed stays 0
    rw [if_neg hl] at a9
    obtain ⟨k3, _, A3, W3, _, C3⟩ := piece_spec a9 A2
    generalize hR3 : stepN k3 R2 = R3 at A3 W3
    have hfin : stepN (k1 + (k2 + k3)) R = R3 := by
      rw [stepN_add, hR1, stepN_add, hR2, hR3]
    have ek : ∀ j ∈ watchH sy, R3.ram.get! j = R.ram.get! j := fun j hj => by
      have hl' : j < 2048 := by
        simp only [watchH, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact I_lt _
      rw [W3 _ (by simp only [watchA]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hj)) hl', hk _ hj hl']
    have hX17 := hX.a17
    have hv3 : R3.ram.get! (I sy.Player_X_Speed) = 0 := by
      rw [ek _ (by simp [watchH])]
      exact hv
    refine ⟨k1 + (k2 + k3), by rw [hfin]; exact A3, ?_, ?_, ?_, ?_⟩
    · rw [hfin, hv3]
      show (sbyte 0).natAbs + 1 ≤ _
      have h0 : sbyte 0 = 0 := rfl
      rw [h0]
      omega
    · right
      rw [hfin]
      exact hv3
    · rw [hfin]
      exact ⟨ek _ (by simp [watchH]), ek _ (by simp [watchH]), ek _ (by simp [watchH])⟩
    · exact InFrameN.add' C1 hR1 (InFrameN.add' C2 hR2 C3)

/-- **To the end of the move, with the move, from the speed 0** (as `air_pathA`): from the player's routine in the air with `v = 0` and any stored speed the frame
comes to `PlayerSubs` with `|v| ≤ A − 1` and the position moved by `16·v`, modulo the size of the position -/
theorem air_pathAZ {m0 : Machine} {S : UInt8} {R : Machine} (hOK : modelOK sy m0 S = true) (hX : airOK sy m0 S = true) (hZ : fricZeroCheck sy m0 = true)
    (h : VertAir.AtV sy (Rom.of m0) S R) (hst : stOf (caseOf sy R).n ≠ 0) (hv : R.ram.get! (I sy.Player_X_Speed) = 0) :
    ∃ k, (stepN k R).pc = sy.PlayerSubs ∧ (sbyte ((stepN k R).ram.get! (I sy.Player_X_Speed))).natAbs + 1 ≤ sy.AirFastSpeed.toNat ∧
      (posP sy (stepN k R) - posP sy R - 16 * sbyte ((stepN k R).ram.get! (I sy.Player_X_Speed))) % 0x1000000 = 0 ∧ InFrameN (Rom.of m0) R k := by
  have hF := facts_of hOK
  have hb := base_good hF.base
  obtain ⟨k1, A1, V1, _, S1, C1⟩ := air_c4Z hb hF (airFacts_of hX) hZ h hst hv
  obtain ⟨t, ht, hte⟩ := hF.anyT _ (caseOf_memV h)
  have e4 : t = (planOf sy m0 S (caseOf sy R)).c4 := cutSame_eq hte
  have htl := hF.tails t ht
  rw [e4] at htl
  obtain ⟨k2, _, _, p2, v2, _, _, _, _, q2, C2⟩ := tail_spec htl hF.digits A1
  have e : stepN (k1 + k2) R = stepN k2 (stepN k1 R) := stepN_add _ _ _
  have ePk : posP sy (stepN k1 R) = posP sy R := by
    rw [posP_eq, posP_eq]
    obtain ⟨s1, s2, s3⟩ := S1
    show posOf ((stepN k1 R).ram.get! (I sy.Player_PageLoc)) ((stepN k1 R).ram.get! (I sy.Player_X_Position)) ((stepN k1 R).ram.get! (I sy.SprObject_X_MoveForce)) =
      posOf (R.ram.get! (I sy.Player_PageLoc)) (R.ram.get! (I sy.Player_X_Position)) (R.ram.get! (I sy.SprObject_X_MoveForce))
    rw [s1, s2, s3]
  refine ⟨k1 + k2, by rw [e]; exact p2, by rw [e, v2]; exact V1, ?_, InFrameN.add C1 C2⟩
  rw [e, v2, ← ePk]
  exact q2

/-- **To the end of the move, with the stored speed, from the speed 0** (as `air_pathB`): from the player's routine in the air with `v = 0` and any stored speed the
frame comes to `PlayerSubs` with the stored speed at most `A − 1` or the speed 0 (the walk `storedTailOK` from the mover writes neither the speed nor the stored
speed) -/
theorem air_pathBZ {m0 : Machine} {S : UInt8} {R : Machine} (hOK : modelOK sy m0 S = true) (hso : storedOK sy m0 S = true) (hX : airOK sy m0 S = true)
    (hZ : fricZeroCheck sy m0 = true) (h : VertAir.AtV sy (Rom.of m0) S R) (hst : stOf (caseOf sy R).n ≠ 0) (hv : R.ram.get! (I sy.Player_X_Speed) = 0) :
    ∃ k, (stepN k R).pc = sy.PlayerSubs ∧
      (((stepN k R).ram.get! (I sy.Player_XSpeedAbsolute)).toNat + 1 ≤ sy.AirFastSpeed.toNat ∨ (stepN k R).ram.get! (I sy.Player_X_Speed) = 0) ∧
      InFrameN (Rom.of m0) R k := by
  have hF := facts_of hOK
  have hb := base_good hF.base
  simp only [storedOK, Bool.and_eq_true, List.all_eq_true] at hso
  obtain ⟨k1, A1, _, B1, _, C1⟩ := air_c4Z hb hF (airFacts_of hX) hZ h hst hv
  obtain ⟨t, ht, hte⟩ := hF.anyT _ (caseOf_memV h)
  have e4 : t = (planOf sy m0 S (caseOf sy R)).c4 := cutSame_eq hte
  have htl := hso.2 t ht
  rw [e4] at htl
  obtain ⟨k2, _, A2, W2, _, C2⟩ := piece_spec htl A1
  have e : stepN (k1 + k2) R = stepN k2 (stepN k1 R) := stepN_add _ _ _
  refine ⟨k1 + k2, by rw [e]; exact A2.pc, ?_, InFrameN.add C1 C2⟩
  rw [e, W2 _ (by simp) (I_lt _), W2 _ (by simp) (I_lt _)]
  exact B1

end takeZero

end Smbrta.FrameModel
