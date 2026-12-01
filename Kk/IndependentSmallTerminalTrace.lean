import Kk.IndependentSmallTerminalIntervals
import Mathlib.Tactic

/-! Exact whole-history reconstruction by the past-aware terminal completion induction. -/

namespace Kk
open HensonOneType IndependentSmall

theorem independentCheckpoint_terminal_trace
    (Esrc Etgt : Nat → Nat → Bool) (e : Nat → Nat)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (es : List Step) :
    ∀ (d remaining : Nat) (p : Profile) (past : Finset Nat)
      (C : IndependentCheckpoint Esrc Etgt e d past),
      (⟨d,remaining,p⟩ : State) ∈ states tripleCertificate →
      Accepts ⟨d,remaining,p⟩ es →
      lowerPhysical_readAge C.src C.ms = readAge d p →
      ∃ (R : TerminalCompletion C (d+remaining)) (H : Nat),
        C.mt ≤ H ∧ (∀ x ∈ R.tgt, x.level < H) ∧
        scanObservations (terminalEvent R.tgt) C.mt (H-C.mt) =
          es.map observeStep := by
  classical
  induction es with
  | nil =>
      intro d remaining p past C hPresent hAccept hProfile
      have h : d = 0 ∧ remaining = 0 := hAccept
      obtain ⟨hd,hr⟩ := h
      subst d
      subst remaining
      refine ⟨TerminalCompletion.empty C,C.mt,le_rfl,?_,?_⟩
      · intro x hx
        change x ∈ (∅ : Finset (HensonOneType 4 Etgt)) at hx
        simp at hx
      · simp [scanObservations]
  | cons a es ih =>
      intro d remaining p past C hPresent hAccept hProfile
      let s : State := ⟨d,remaining,p⟩
      have hA : ¬ Terminal s ∧ a ∈ outgoing s ∧ Accepts a.next es := hAccept
      have hNext := certificate_successor_present s a hPresent hA.2.1
      have hLegal := (tripleCertificate_good s hPresent).1
      have hd3 : d ≤ 3 := by
        have h := hLegal.1
        change d+remaining ≤ 3 at h
        omega
      obtain ⟨hd,hCases⟩ := outgoing_cases s a hA.2.1
      change 0 < d at hd
      change
        (∃ q ∈ covers d p, a = ⟨.cover,⟨d,remaining,q⟩⟩) ∨
        (remaining ≠ 0 ∧ ∃ j : Fin d,
          a = ⟨.split j.val,⟨d+1,remaining-1,splitProfile d p j.val⟩⟩) ∨
        (∃ j : Fin d, codeReady d p j.val = true ∧
          a = ⟨.code j.val,⟨d-1,remaining,codeProfile d p j.val⟩⟩) at hCases
      rcases hCases with hCover | hSplit | hCode
      · obtain ⟨q,hq,ha⟩ := hCover
        subst a
        have hqLegal := (tripleCertificate_good _ hNext).1
        have hAge : IsIntegerGraphAge d 4 (readAge d p) := legal_readAge s hLegal
        have hCov : AgeCover (IsIntegerGraphAge d 4) (readAge d q)
            (lowerPhysical_readAge C.src C.ms) := by
          rw [hProfile]
          exact (mem_covers_iff_ageCover d hd3 p q hLegal.2.1 hqLegal.2.1 hAge).mp hq
        obtain ⟨D,c,hExt,hDage,hcL,hcR,_hBefore,hAfter,hOnly⟩ :=
          independentCheckpoint_cover C hd hSrcAvoid hDense hAvoid he hInduced
            (readAge d q) hCov
        obtain ⟨R,H,hDH,hBound,hScan⟩ := ih d remaining q past D hNext hA.2.2 hDage
        let R' := R.pullback C id (fun i => ⟨i,rfl⟩) (fun i => (hExt i).2)
        have hInterval := terminalScan_cover C D R.tgt hd3 c
          (fun i => (hExt i).2) hcL hcR R.coversFront hOnly
        rw [hAfter,encodeAge_readAge d hd3 q hqLegal.2.1] at hInterval
        refine ⟨R',H,by omega,hBound,?_⟩
        change scanObservations (terminalEvent R.tgt) C.mt (H-C.mt) = _
        rw [scanObservations_interval_append _ C.mt D.mt H (by omega) hDH,
          hInterval,hScan]
        rfl
      · obtain ⟨hr,j,ha⟩ := hSplit
        subst a
        have hWidth : d+1 ≤ 3 := by
          have h := hLegal.1
          change d+remaining ≤ 3 at h
          omega
        obtain ⟨D,c,hExt,hDage,hcL,hcR,hAgree,hNeg,hPos,hBefore,hAfter⟩ :=
          independentCheckpoint_split C hWidth hSrcAvoid hDense hAvoid he hInduced
            p hProfile j
        obtain ⟨R,H,hDH,hBound,hScan⟩ := ih (d+1) (remaining-1) (splitProfile d p j.val) past D
          hNext hA.2.2 hDage
        have hPi : Function.Surjective (collapseSort d j) := by
          intro i
          exact ⟨Fin.succAboveEmb (positiveDaughter d j) i,
            (orderedSplit_label_data d hWidth j).2.2.2.1 i⟩
        have hCount : d+1+(remaining-1) = d+remaining := by omega
        have hqLegal := (tripleCertificate_good _ hNext).1
        have hInterval := terminalScan_split C D R.tgt hWidth j c
          (fun i => (hExt i).2) hcL hcR hAgree hNeg hPos hBefore hAfter R.coversFront
        rw [hDage,encodeAge_readAge (d+1) hWidth _ hqLegal.2.1] at hInterval
        rw [← hCount]
        let R' := R.pullback C (collapseSort d j) hPi (fun i => (hExt i).2)
        refine ⟨R',H,by omega,hBound,?_⟩
        change scanObservations (terminalEvent R.tgt) C.mt (H-C.mt) = _
        rw [scanObservations_interval_append _ C.mt D.mt H (by omega) hDH,
          hInterval,hScan]
        rfl
      · obtain ⟨j,hReady,ha⟩ := hCode
        subst a
        cases d with
        | zero => omega
        | succ d =>
            have hWidth : d+1 ≤ 3 := hd3
            have hLegalCode : RealCodeReady (d+1)
                (lowerPhysical_readAge C.tgt C.mt) j := by
              rw [← C.sameAge,hProfile]
              exact (codeReady_iff_real (d+1) hWidth p j).mp hReady
            obtain ⟨x,pre,D,_hX,_hFibre,hFresh,hcL,hcR,hPre,hPC,_hPI,hExt,
              hDage,hBefore,hAfter⟩ :=
              independentCheckpoint_code C hAvoid he hInduced j hLegalCode
            have hNewAge : lowerPhysical_readAge D.src D.ms =
                readAge d (codeProfile (d+1) p j.val) := by
              rw [hDage,hProfile,readAge_codeProfile_image d hWidth p j]
            obtain ⟨R,H,hDH,hBound,hScan⟩ := ih d remaining (codeProfile (d+1) p j.val)
              (insert x.level past) D hNext hA.2.2 hNewAge
            have hCount : d+remaining+1 = d+1+remaining := by omega
            have hqLegal := (tripleCertificate_good _ hNext).1
            have hd' : d ≤ 3 := by omega
            have hInterval := terminalScan_code C x D R.tgt pre j hcL hcR hPre
              (fun i => (hExt i).2) hBefore hAfter R.coversFront
            rw [← D.sameAge,hNewAge,
              encodeAge_readAge d hd' _ hqLegal.2.1] at hInterval
            rw [← hCount]
            let R' := TerminalCompletion.addCode C x R pre j hFresh hPre hPC
              (fun i => (hExt i).2)
            have hSuffix :
                scanObservations (terminalEvent (insert (pre j) R.tgt)) D.mt (H-D.mt) =
                  es.map observeStep := by
              refine (scanObservations_congr _ _ _ _ (fun k hk _ => ?_)).trans hScan
              exact terminalEvent_insert_earlier R.tgt (pre j) k
                (by rw [(hPre j).1]; omega)
            refine ⟨R',H,by omega,?_,?_⟩
            · intro y hy
              change y ∈ insert (pre j) R.tgt at hy
              rcases Finset.mem_insert.mp hy with heq | hm
              · rw [heq,(hPre j).1]
                omega
              · exact hBound y hm
            · change scanObservations (terminalEvent (insert (pre j) R.tgt))
                C.mt (H-C.mt) = _
              rw [scanObservations_interval_append _ C.mt D.mt H (by omega) hDH,
                hInterval,hSuffix]
              rfl

/-- The actual terminal set itself determines the accepted word.
The cut bound H is removed using neutrality of empty fronts. -/
theorem independent_root_terminal_observations
    (Esrc Etgt : Nat → Nat → Bool) (e : Nat → Nat)
    (hSrcAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Esrc))
    (hDense : OnePointLeftDense Esrc 4)
    (hAvoid : ∀ bad, bad ∈ hensonForbiddenFamily 4 (by decide) →
      bad.Avoids (normalizedGraphModel Etgt))
    (he : Function.Injective e)
    (hInduced : ∀ a b, a ≠ b → Esrc a b = Etgt (e a) (e b))
    (remaining : Nat) (es : List Step)
    (hPresent : (⟨1,remaining,[3]⟩ : State) ∈ states tripleCertificate)
    (hAccept : Accepts ⟨1,remaining,[3]⟩ es) :
    ∃ (C : IndependentCheckpoint Esrc Etgt e 1 ∅)
      (R : TerminalCompletion C (1+remaining)),
      terminalObservationWord R.tgt = es.map observeStep := by
  obtain ⟨C,_hms,hmt,hRoot⟩ := independentCheckpoint_root Esrc Etgt e hSrcAvoid hDense
  have hProfile : lowerPhysical_readAge C.src C.ms = readAge 1 [3] := by
    rw [hRoot]
    funext T
    have hMask : ∀ T : Support 1, supportMask 1 T = 1 := by decide
    simp [readAge,hMask T,capacity]
  obtain ⟨R,H,_hH,hBound,hScan⟩ :=
    independentCheckpoint_terminal_trace Esrc Etgt e hSrcAvoid hDense hAvoid he hInduced
      es 1 remaining [3] ∅ C hPresent hAccept hProfile
  rw [hmt,Nat.sub_zero] at hScan
  exact ⟨C,R,(terminalScan_root_eq_word R.tgt H hBound).symm.trans hScan⟩

end Kk
