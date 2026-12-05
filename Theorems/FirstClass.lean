import Theorems.LoopTime

/-!
# The room's first frame starts in a class of the walks

Round 46 (`ChainEnd`) asked the two fields `roomLateU` and `roomReads` on the frames `ChainEnd.U4`: the room's first frame `b`, a chain's fourth frame and later
ones, and the frame after a chain of four or more. On the room's first frame the walks did not know the screen's first buffer, so the frame was in no class.

Here a check over the rows of the time of the first change (`firstCheck`) asks that every state with control in those rows knows the control of the screen's
buffers at 0 and the bytes of a pattern of `L`. A machine with control in the rows is then in the class of `L` (`first_pat`). With it the room's first frame is
walked by walk (ii) from its pattern, and the two fields are asked only on the frames `U5` (`U4` without the room's first frame): a chain's fourth frame and
later ones, and the frame after a chain of four or more (`loop_sites_first`).

`loop_sites_first` is `LoopTime.loop_sites_of_rows` with the new premise and the fields on `U5`; `Route.ChangesK.roomSites` uses it. No game data.
Page: `1-1/d-2-4-2-18-FirstClass.md`.
-/

namespace Smbrta.FirstClass

open PipeTransition (frame)
open PipeTransitionAll (Names go)
open TaintRun
open SideChangeBound
open SideChangeEnd
open PipeChangeEnd (Data InRowsT timeRows timeCtx)
open PipeEntryRule (trace frame_trace nxt)
open ScreenPage (Places SiteOK PlacesOK CfgS Aids RoomCond clampS weaken coverS startsR writeAddr)
open RoomPause (Reg pstep Ph InCls)
open SiteParts (Late Off)
open RoomLate (LateS timeOK late_of_time RestS sndDot fixCuts chkT siteOK_of_T)
open SideRead (stAtOf rtOK wsetOK finX XInv xinv_step xinv_stop xinv_zero no_xAt xChk xFacts)
open BufferRecords (U InPat ctlIs anyPat)
open ChainRecords (U2 u2_next)
open ChainEnd (U4 u4_six u4_four)
open EntryBuffer (ctlI)
open ScreenPage (placesR envR refR)
open LoopTime

/-! ## The check over the rows -/

/-- a state of a row: it knows the bytes that decide control, and if it has control, it knows the control `c` at 0 and the bytes of a pattern of `L` -/
def rowPat (sy : Syms) (c : Nat) (L : List (List (Nat × UInt8))) (S : AS) : Bool :=
  (SurfaceFrames.ctlBytes sy).all (knowsAd S) && (!controllable sy (mOf S) || (ctlIs c 0 S && anyPat L S))

/-- every state of the rows -/
def rowsPat (sy : Syms) (c : Nat) (L : List (List (Nat × UInt8))) (l : List Row) : Bool := l.all fun w => w.R.all (rowPat sy c L)

/-- **The check on the ROM at the room's first control**: every state with control in the rows of the time of the first change knows the control of the
screen's buffers at 0 and the bytes of a pattern of `L` -/
def firstCheck (sy : Syms) (nm : Names) (d : Data) (e : Machine) (nmS : Names) (L : List (List (Nat × UInt8))) : Bool :=
  rowsPat sy (ctlI nmS) L (timeRows (timeCtx sy nm d e) d e)

variable {sy : Syms} {nm nmS : Names} {d : Data} {e m0 : Machine}

theorem pat_of_invL {C : Ctx} {c : Nat} {L : List (List (Nat × UInt8))} (hc : c < 2048) (hI : ∀ s ∈ L, ∀ p ∈ s, p.1 < 4096) :
    ∀ {l : List Row}, rowsPat sy c L l = true → ∀ {m : Machine}, InvL C l m → controllable sy m = true → InPat c 0 L m
  | [], _, _, h, _ => by cases h
  | w :: t, hl, _, h, hm => by
    simp only [rowsPat, List.all_cons, Bool.and_eq_true] at hl
    rcases h with ⟨S, hS, hs⟩ | h
    · have hr := List.all_eq_true.1 hl.1 S hS
      simp only [rowPat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hr
      obtain ⟨hk, hr⟩ := hr
      rcases hr with h1 | ⟨h1, h2⟩
      · have := SurfaceFrames.controllable_of_known hs hk hm
        rw [this] at h1
        cases h1
      · exact BufferRecords.inPat_of hc hI h1 h2 hs
    · exact pat_of_invL hc hI hl.2 h hm

/-- **The room's first control is in the class of `L`**: a machine with control in the rows of the time of the first change knows the control at 0 and the
bytes of a pattern of `L` -/
theorem first_pat {L : List (List (Nat × UInt8))} (hL : firstCheck sy nm d e nmS L = true) (hc : ctlI nmS < 2048) (hI : ∀ s ∈ L, ∀ p ∈ s, p.1 < 4096)
    {m : Machine} (h : InRowsT sy nm d e m) (hm : controllable sy m = true) : InPat (ctlI nmS) 0 L m :=
  pat_of_invL hc hI hL h hm

/-- a state that passes the row check with `L` passes it with any list that holds the patterns of `L` -/
theorem rowPat_mono {c : Nat} {L L' : List (List (Nat × UInt8))} (hs : ∀ s ∈ L, s ∈ L') {S : AS} (h : rowPat sy c L S = true) :
    rowPat sy c L' S = true := by
  simp only [rowPat, anyPat, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨hk, h⟩ := h
  refine ⟨hk, ?_⟩
  rcases h with h | ⟨h1, s, hs1, hs2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, s, hs s hs1, hs2⟩

/-- **The check holds with more patterns**: `firstCheck` with `L` gives it with any list that holds the patterns of `L` (for example `L ++ P₀`) -/
theorem firstCheck_mono {L L' : List (List (Nat × UInt8))} (hs : ∀ s ∈ L, s ∈ L') (h : firstCheck sy nm d e nmS L = true) :
    firstCheck sy nm d e nmS L' = true := by
  simp only [firstCheck, rowsPat, List.all_eq_true] at h ⊢
  exact fun w hw S hS => rowPat_mono hs (h w hw S hS)

/-! ## The frames whose start may be in no class -/

/-- **The frames whose start may be in no class, after the room's first frame**: `ChainEnd.U4` without `n = b`: a frame after three frames that start with
the control of the screen's buffers at 6 that starts with it at 6 too (a chain's fourth frame or later), and a frame after four such frames -/
def U5 (c : Nat) (seq : Nat → Machine) (b n : Nat) : Prop :=
  b + 2 < n ∧ (seq (n - 1)).ram.get! c = 6 ∧ (seq (n - 2)).ram.get! c = 6 ∧ (seq (n - 3)).ram.get! c = 6 ∧
    ((seq n).ram.get! c = 6 ∨ (b + 3 < n ∧ (seq (n - 4)).ram.get! c = 6))

/-- `U5` asks less than `ChainEnd.U4` -/
theorem u4_of_u5 {c : Nat} {seq : Nat → Machine} {b n : Nat} (h : U5 c seq b n) : U4 c seq b n := Or.inr h

/-- after the room's first frame `U4` is `U5` -/
theorem u5_of_u4 {c : Nat} {seq : Nat → Machine} {b n : Nat} (h : U4 c seq b n) (hb : b < n) : U5 c seq b n := by
  rcases h with e | h
  · omega
  · exact h

/-! ## The room's frames -/

section
variable {T : List StepWrites.SState}

/-- **`SiteOK` on every instruction of every frame of the room, with the room's first frame in the class of `L`**: as `LoopTime.loop_sites_of_rows` (round 46),
with the check over the rows `firstCheck` on the same `L`, and the time of the screen update's loop and the reads through its pointer (the fields
`roomLateU`, `roomReads`) asked only on the frames `U5`: a chain's fourth frame and later ones, and the frame after a chain of four or more. The room's first
frame starts in the class of `L` (`first_pat`), so walk (ii) takes it (`rec_frame2B`), as every other frame that starts with the control at 0. -/
theorem loop_sites_first {V : List (Machine × List Nat)} {T : List StepWrites.SState} {L L6 M6 N6 : List (List (Nat × UInt8))}
    (hF : RoomMap.MapFacts sy nmS m0) (hc : RoomMap.startCheckT sy nm d (PipeTransition.entry m0) nmS m0 = true) (hK : BufferControl.keepCheck sy nmS m0 = true)
    (hs : BufferControl.startCheckC sy nm d (PipeTransition.entry m0) nmS m0 = true) (hM : RoomMusic.Facts sy m0 nm d V nmS T)
    (hO : recCheckB sy nmS m0 T L (L6, M6, N6) = true) (hL : firstCheck sy nm d (PipeTransition.entry m0) nmS L = true)
    {seq : Nat → Machine} {inp : Nat → UInt8} (next : ∀ n, seq (n + 1) = frame (seq n) (inp n)) {b a : Nat}
    (hin : InRowsT sy nm d (PipeTransition.entry m0) (seq b)) (hctl : controllable sy (seq b) = true) (h0 : ScreenPage.Room sy nmS m0 (seq b))
    (rest : ∀ n, b ≤ n → n < a → ∀ j, ReadTiles.HeadFree (placesR sy nmS m0) (RoomMap.mapRef m0) (trace (seq n) (inp n) j))
    (lateU : ∀ n, b ≤ n → n < a → U5 (ctlI nmS) seq b n → ∀ j, LateS (scrL sy m0) SoundTime.scrDot (trace (seq n) (inp n) j))
    (reads : ∀ n, b ≤ n → n < a → U5 (ctlI nmS) seq b n → ∀ j, SiteParts.ReadsAt (SiteParts.ptrS sy m0) (trace (seq n) (inp n) j))
    (off6 : ∀ n, b < n → n < a → (seq n).ram.get! (ctlI nmS) = 6 → (seq (n - 1)).ram.get! (ctlI nmS) = 6 →
      (b + 1 < n ∧ (seq (n - 2)).ram.get! (ctlI nmS) = 6) → ∀ j,
      ((b + 2 < n ∧ (seq (n - 3)).ram.get! (ctlI nmS) = 6) ∨ (trace (seq n) (inp n) j).ram.get! (ctlI nmS) = 6) →
      Off (placesR sy nmS m0) (trace (seq n) (inp n) j))
    (stay : ∀ n, b ≤ n → n < a → (seq n).ram.get! (placesR sy nmS m0).rtI = (refR m0).ram.get! (placesR sy nmS m0).rtI)
    (hkR : SizeKeep.KeepOK sy nmS m0 (SizeKeep.sizeI sy) (SizeKeep.refSize sy m0)) (hk0 : SizeKeep.KeepOK sy nmS m0 (SizeKeep.sizeI sy) 0)
    (hsz : (seq b).ram.get! (SizeKeep.sizeI sy) = SizeKeep.refSize sy m0 ∨ (seq b).ram.get! (SizeKeep.sizeI sy) = 0) :
    ∀ n, b ≤ n → n < a → ∀ j, SiteOK (placesR sy nmS m0) (trace (seq n) (inp n) j) := by
  have hr0 : (refR m0).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0 := (size_parts (walk1B_parts (recB_parts hO).2.2.2.2.1).1).1
  have hq : RoomMusic.emq nmS < 2048 := by
    have : RoomMusic.emq nmS ≤ 0x7FF := Nat.and_le_right
    omega
  obtain ⟨hx, ht⟩ := RoomMusic.start_of_invL hq hM.bit hM.start hin hctl
  have hm0 : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) (seq b) := RoomMusic.roomCond_append h0 hx
  -- round 47: the room's first frame is in the class of `L` (`first_pat`)
  have hfirst : InPat (ctlI nmS) 0 L (seq b) := first_pat hL (recB_parts hO).2.1 (BufferRecords.idx_of_all (recB_parts hO).2.2.1) hin hctl
  have key : ∀ k, b + k ≤ a → (∀ n, b ≤ n → n < b + k → ∀ j, SiteOK (placesR sy nmS m0) (trace (seq n) (inp n) j)) ∧
      (b + k < a → RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) (seq (b + k)) ∧ InCls (RoomMusic.regM sy m0 nmS T) (seq (b + k)) ∧
        (InPat (ctlI nmS) 0 L (seq (b + k)) ∨ InPat (ctlI nmS) 6 L6 (seq (b + k)) ∨
          (InPat (ctlI nmS) 6 M6 (seq (b + k)) ∧ b < b + k ∧ (seq (b + k - 1)).ram.get! (ctlI nmS) = 6) ∨
          (InPat (ctlI nmS) 6 N6 (seq (b + k)) ∧ b + 1 < b + k ∧ (seq (b + k - 1)).ram.get! (ctlI nmS) = 6 ∧ (seq (b + k - 2)).ram.get! (ctlI nmS) = 6) ∨
          U5 (ctlI nmS) seq b (b + k)) ∧
        MapIn sy nmS m0 (seq (b + k))) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun n h1 h2 => by omega, fun _ => ⟨hm0, ht, Or.inl hfirst, by rw [Nat.add_zero]; exact ⟨RoomMap.tiles_of_rows hc hin hctl, ReadTiles.zero_of_rows hF hc hin hctl⟩⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨sites, hmk⟩ := ih (by omega)
      obtain ⟨hmc, hcls, hC, hV⟩ := hmk (by omega)
      have hctl06 := BufferControl.ctl_of_rows hF hc hK hs next hin hctl (a := b + k) sites (fun q a1 a2 => stay q a1 (by omega)) (b + k) (by omega) (Nat.le_refl _)
      have hR := rest (b + k) (by omega) (by omega)
      -- the size at the frame's start: the frames before keep it (`SizeKeep.byte_all`)
      have hz : (seq (b + k)).ram.get! (SizeKeep.sizeI sy) &&& 0xFE = 0 := by
        rcases hsz with e0 | e0
        · rw [SizeKeep.byte_all hkR next h0 e0 sites (fun q a1 a2 => stay q a1 (by omega)) (b + k) (by omega) (Nat.le_refl _)]
          exact hr0
        · rw [SizeKeep.byte_all hk0 next h0 e0 sites (fun q a1 a2 => stay q a1 (by omega)) (b + k) (by omega) (Nat.le_refl _)]
          rfl
      have hRS : U5 (ctlI nmS) seq b (b + k) → ∀ j, RestU (placesR sy nmS m0) (RoomMap.mapRef m0) (SiteParts.ptrS sy m0) (scrL sy m0) SoundTime.scrDot (trace (seq (b + k)) (inp (b + k)) j) :=
        fun hu j => ⟨reads (b + k) (by omega) (by omega) hu j, hR j, lateU (b + k) (by omega) (by omega) hu j⟩
      have hRT : ∀ j, RestB (placesR sy nmS m0) (RoomMap.mapRef m0) noQ sndDot (trace (seq (b + k)) (inp (b + k)) j) := fun j =>
        ⟨lateS_noQ sndDot _, hR j⟩
      -- the class of the next frame (round 42: also `M6` after a chain's first frame; round 44: `N6` after a chain's second frame, and `U3` after a chain's
      -- third frame; round 46: `L` after a chain's third frame that ends with the control at 0, `U4` after one that ends with it at 6 and after a chain's
      -- fourth frame or a later one)
      -- the frame `b + k`: `FrameOut`, and the class of the next frame; the block buffers' tiles at its end
      have hnow0 : FrameOut sy nmS m0 (seq (b + k)) (inp (b + k)) ∧
          (InPat (ctlI nmS) 0 L (frame (seq (b + k)) (inp (b + k))) ∨ InPat (ctlI nmS) 6 L6 (frame (seq (b + k)) (inp (b + k))) ∨
            (InPat (ctlI nmS) 6 M6 (frame (seq (b + k)) (inp (b + k))) ∧ (seq (b + k)).ram.get! (ctlI nmS) = 6) ∨
            (InPat (ctlI nmS) 6 N6 (frame (seq (b + k)) (inp (b + k))) ∧ (seq (b + k)).ram.get! (ctlI nmS) = 6 ∧ b < b + k ∧
              (seq (b + k - 1)).ram.get! (ctlI nmS) = 6) ∨ U4 (ctlI nmS) seq b (b + k + 1) ∨
            (frame (seq (b + k)) (inp (b + k))).ram.get! (placesR sy nmS m0).rtI ≠ rtR sy nmS m0) ∧
          MapIn sy nmS m0 (frame (seq (b + k)) (inp (b + k))) := by
        by_cases hu : U5 (ctlI nmS) seq b (b + k)
        · rcases hctl06 with h0' | h6
          · obtain ⟨h1, h2⟩ := rec_frame1B hK hO hmc hcls h0' (hRS hu) hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · -- the three frames before started with the control at 6 too
            have hprev : b + 2 < b + k ∧ (seq (b + k - 1)).ram.get! (ctlI nmS) = 6 ∧ (seq (b + k - 2)).ram.get! (ctlI nmS) = 6 ∧
                (seq (b + k - 3)).ram.get! (ctlI nmS) = 6 := by
              obtain ⟨e1, e2, e3, e4, _⟩ := hu
              exact ⟨e1, e2, e3, e4⟩
            -- round 44: a chain's fourth frame or later, `Off` from `off6` on every instruction
            have h1 := rec_frame4B hK hO hmc hcls h6 (hRS hu)
              (fun j => off6 (b + k) (by omega) (by omega) h6 hprev.2.1 ⟨by omega, hprev.2.2.1⟩ j (Or.inl ⟨hprev.1, hprev.2.2.2⟩)) hz hV
            exact ⟨h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u4_four hprev.1 h6 hprev.2.1 hprev.2.2.1 hprev.2.2.2))))), ReadTiles.inv_end h1.tiles⟩
        · rcases hC with hp0 | hp6 | ⟨hp7, hb7, hc7⟩ | ⟨hp8, hb8, hc8, hd8⟩ | hu'
          · obtain ⟨h1, h2⟩ := rec_frame2B hK hO hmc hcls hp0 hRT hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · obtain ⟨h1, h2⟩ := rec_frame3B hK hO hmc hcls hp6 hRT hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inl ⟨h2, hp6.1⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · -- a chain's second frame: the walk (vi) from its pattern (`Off` proved; round 44: from every pattern of `M6`, and it ends in `L` or `N6`)
            obtain ⟨h1, h2⟩ := rec_frame6B hK hO hmc hcls hp7 hRT hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hp7.1, hb7, hc7⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · -- round 44: a chain's third frame: the walk (viii) from its pattern; `Off` from `off6` only where the control is 6 (`ChainColour`)
            -- round 46: it ends in the class of `L`, or with the control at 6 (then the next frame is in `U4`), or with another routine
            obtain ⟨h1, h2⟩ := rec_frame8E hK hO hmc hcls hp8 hRT (fun j h => off6 (b + k) (by omega) (by omega) hp8.1 hc8 ⟨hb8, hd8⟩ j (Or.inr h)) hz hV
            refine ⟨h1, ?_, ReadTiles.inv_end h1.tiles⟩
            rcases h2 with h2 | h2 | h2
            · exact Or.inl h2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (u4_six hb8 hp8.1 hc8 hd8 (by rw [next]; exact h2))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
          · exact absurd hu' hu
      -- round 34: `Xbit` on the frame: before the entering frame the side pipe's read is not run (the frame ends with the reference's routine)
      have hxb : ∀ j, SiteParts.Xbit (placesR sy nmS m0) (trace (seq (b + k)) (inp (b + k)) j) := by
        by_cases hl : b + k + 1 < a
        · have hrt : (frame (seq (b + k)) (inp (b + k))).ram.get! (placesR sy nmS m0).rtI = (refR m0).ram.get! (placesR sy nmS m0).rtI := by
            rw [← next]
            exact stay (b + k + 1) (by omega) hl
          have hno := no_xAt hnow0.1.xinv hnow0.1.fend hnow0.1.pcOut hrt
          exact fun j hpc => absurd hpc (hno j)
        · -- round 35: on the entering frame, from the head's cell free in the map, by the walk of `HeadSide` (its check is part of walk (i))
          have hr0 := (size_parts (walk1B_parts (recB_parts hO).2.2.2.2.1).1).1
          exact HeadSide.xbit_of_check (walk1B_c (recB_parts hO).2.2.2.2.1) (cond_size hmc hr0 hz) hnow0.1.sites (fun j => (hnow0.1.tiles j).2)
            hnow0.1.readIn hR
      have hsite : ∀ j, SiteOK (placesR sy nmS m0) (trace (seq (b + k)) (inp (b + k)) j) := fun j => EraseRange.siteOK_of_X (hnow0.1.sites j) (hxb j)
      refine ⟨fun n h1 h2 => ?_, fun hlt => ?_⟩
      · rcases Nat.lt_or_ge n (b + k) with h3 | h3
        · exact sites n h1 h3
        · have e : n = b + k := by omega
          rw [e]
          exact hsite
      · have hstep := RoomPause.pause_step hM.walk hmc hsite hcls
        have e1 : b + (k + 1) = b + k + 1 := rfl
        have hcond : RoomCond (envR sy nmS m0) (refR m0) (RoomMusic.knownM nmS) (seq (b + k + 1)) := by
          rw [next]
          rcases hstep.2 with h3 | ⟨h3, _⟩
          · exact h3
          · exfalso
            apply h3
            rw [← next]
            exact stay (b + k + 1) (by omega) (by omega)
        rw [e1]
        refine ⟨hcond, by rw [next]; exact hstep.1, ?_, by rw [next]; exact hnow0.2.2⟩
        have e2 : b + k + 1 - 1 = b + k := by omega
        rcases hnow0.2.1 with h3 | h3 | ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩ | h3 | h3
        · left; rw [next]; exact h3
        · right; left; rw [next]; exact h3
        · right; right; left
          refine ⟨by rw [next]; exact h3, by omega, ?_⟩
          rw [e2]; exact h4
        · -- round 44: after a chain's second frame that ends with the control at 6
          right; right; right; left
          have e3 : b + k + 1 - 2 = b + k - 1 := by omega
          refine ⟨by rw [next]; exact h3, by omega, ?_, ?_⟩
          · rw [e2]; exact h4
          · rw [e3]; exact h6
        · right; right; right; right; exact u5_of_u4 h3 (by omega)
        · -- round 42: a frame that ends with another routine is the room's last frame
          exfalso
          apply h3
          rw [← next]
          exact stay (b + k + 1) (by omega) (by omega)
  intro n h1 h2
  exact (key (n + 1 - b) (by omega)).1 n h1 (by omega)

end

end Smbrta.FirstClass
