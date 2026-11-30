import Kk.IndependentSmallMachine
import Kk.IndependentSmallCoverSearch
import Kk.IntegerAgeUniversalProperties
import Mathlib.Tactic

/-!
# Exact semantic dictionary for mask tables at widths 0,1,2,3

Finite tests concern only support and weight representations.
The canonicalization and age equivalences hold for arbitrary tables.
-/

namespace Kk.IndependentSmall

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Support (d : Nat) := IntegerGraphSupport d 4
abbrev Weights (d : Nat) := IntegerCliqueWeights d 4

def supportMask (d : Nat) (T : Support d) : Nat :=
  T.1.sum (fun i => 2^i.val)

def encodeWeight (d : Nat) (w : Weights d) : Nat :=
  Finset.univ.sum (fun i : Fin d => 4^i.val * (w.1 i).val)

/-- Every nonempty support is named exactly once. -/
theorem supportMask_image (d : Nat) (hd : d ≤ 3) :
    (Finset.univ : Finset (Support d)).image (supportMask d) = (masks d).toFinset := by
  interval_cases d <;> decide

theorem supportMask_injective (d : Nat) (hd : d ≤ 3) :
    ∀ S T : Support d, supportMask d S = supportMask d T → S = T := by
  interval_cases d <;> decide

/-- All normalized integer multiplicities, including repeated
vertices of the same sort, appear in the computational enumeration. -/
theorem encodeWeight_image (d : Nat) (hd : d ≤ 3) :
    (Finset.univ : Finset (Weights d)).image (encodeWeight d) = (weights d).toFinset := by
  interval_cases d <;> decide

theorem mass_encodeWeight (d : Nat) (hd : d ≤ 3) :
    ∀ (w : Weights d) (T : Support d),
      mass d (encodeWeight d w) (supportMask d T) = integerCliqueOnSupport w T := by
  interval_cases d <;> decide

theorem supportMask_mem (d : Nat) (hd : d ≤ 3) (T : Support d) :
    supportMask d T ∈ masks d := by
  have h : supportMask d T ∈ (Finset.univ : Finset (Support d)).image (supportMask d) :=
    Finset.mem_image.mpr ⟨T,Finset.mem_univ _,rfl⟩
  rw [supportMask_image d hd] at h
  exact List.mem_toFinset.mp h

theorem supportMask_surj (d : Nat) (hd : d ≤ 3) (m : Nat) (hm : m ∈ masks d) :
    ∃ T : Support d, supportMask d T = m := by
  have h : m ∈ (masks d).toFinset := List.mem_toFinset.mpr hm
  rw [← supportMask_image d hd] at h
  obtain ⟨T,_,hT⟩ := Finset.mem_image.mp h
  exact ⟨T,hT⟩

theorem encodeWeight_mem (d : Nat) (hd : d ≤ 3) (w : Weights d) :
    encodeWeight d w ∈ weights d := by
  have h : encodeWeight d w ∈
      (Finset.univ : Finset (Weights d)).image (encodeWeight d) :=
    Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  rw [encodeWeight_image d hd] at h
  exact List.mem_toFinset.mp h

theorem encodeWeight_surj (d : Nat) (hd : d ≤ 3) (n : Nat) (hn : n ∈ weights d) :
    ∃ w : Weights d, encodeWeight d w = n := by
  have h : n ∈ (weights d).toFinset := List.mem_toFinset.mpr hn
  rw [← encodeWeight_image d hd] at h
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp h
  exact ⟨w,hw⟩

def readAge (d : Nat) (p : Profile) (T : Support d) : Nat :=
  capacity p (supportMask d T)

/-- Computational feasibility is exactly the full actual integer
constraint system, not just its singleton or pair shadow. -/
theorem feasible_encodeWeight_iff (d : Nat) (hd : d ≤ 3) (p : Profile)
    (w : Weights d) :
    encodeWeight d w ∈ feasibleWeights d p ↔
      WitnessRespects integerCliqueOnSupport (readAge d p) w := by
  simp only [feasibleWeights,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h⟩ T
    have hh := h (supportMask d T) (supportMask_mem d hd T)
    rw [mass_encodeWeight d hd w T] at hh
    exact hh
  · intro h
    refine ⟨encodeWeight_mem d hd w,?_⟩
    intro m hm
    obtain ⟨T,rfl⟩ := supportMask_surj d hd m hm
    rw [mass_encodeWeight d hd w T]
    exact h T

theorem maxList_le_iff (xs : List Nat) (n : Nat) :
    maxList xs ≤ n ↔ ∀ x ∈ xs, x ≤ n := by
  induction xs with
  | nil => simp [maxList]
  | cons x xs ih => simp [maxList,max_le_iff,ih]

/-- The arithmetic maximum agrees with the mathematical finite
supremum for an arbitrary raw table. -/
theorem canonicalValue_eq (d : Nat) (hd : d ≤ 3) (p : Profile) (T : Support d) :
    canonicalValue d p (supportMask d T) =
      integerGraphAgeCanonical d 4 (readAge d p) T := by
  classical
  apply le_antisymm
  · unfold canonicalValue
    rw [maxList_le_iff]
    intro x hx
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    have hnW : n ∈ weights d := (List.mem_filter.mp (show n ∈ (weights d).filter
      (fun w => (masks d).all (fun m => decide (mass d w m ≤ capacity p m))) from hn)).1
    obtain ⟨w,hw⟩ := encodeWeight_surj d hd n hnW
    subst n
    rw [mass_encodeWeight d hd w T]
    exact witnessValue_le_canonical integerCliqueOnSupport (readAge d p) w
      ((feasible_encodeWeight_iff d hd p w).mp hn) T
  · unfold integerGraphAgeCanonical finiteWitnessCanonical
    apply Finset.sup_le
    intro w hw
    have hFeas : WitnessRespects integerCliqueOnSupport (readAge d p) w :=
      (Finset.mem_filter.mp hw).2
    have hMem := (feasible_encodeWeight_iff d hd p w).mpr hFeas
    have hBound := (maxList_le_iff
      ((feasibleWeights d p).map (fun n => mass d n (supportMask d T)))
      (canonicalValue d p (supportMask d T))).mp (le_refl _)
    have hh := hBound (mass d (encodeWeight d w) (supportMask d T))
      (List.mem_map.mpr ⟨encodeWeight d w,hMem,rfl⟩)
    rwa [mass_encodeWeight d hd w T] at hh

/-- Numeric indexing on the actual mapped support-mask list. -/
theorem capacity_map_masks (d : Nat) (hd : d ≤ 3) (f : Nat → Nat)
    (m : Nat) (hm : m ∈ masks d) :
    capacity ((masks d).map f) m = f m := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  have hlt : i < 2^d-1 := List.mem_range.mp hi
  have hPow : 2^d-1 ≤ 7 := by interval_cases d <;> decide
  have hi7 : i < 7 := by omega
  interval_cases i <;> interval_cases d <;> norm_num at hlt ⊢ <;> (first | rfl | omega)

theorem canonical_length (d : Nat) (p : Profile) :
    (canonical d p).length = 2^d-1 := by
  simp [canonical,masks]

/-- Actual canonicalization commutes with the literal table reader. -/
theorem readAge_canonical (d : Nat) (hd : d ≤ 3) (p : Profile) :
    readAge d (canonical d p) = integerGraphAgeCanonical d 4 (readAge d p) := by
  funext T
  unfold readAge canonical
  rw [capacity_map_masks d hd _ _ (supportMask_mem d hd T)]
  exact canonicalValue_eq d hd p T

theorem readAge_injective_of_length (d : Nat) (hd : d ≤ 3) (p q : Profile)
    (hp : p.length = 2^d-1) (hq : q.length = 2^d-1)
    (h : readAge d p = readAge d q) : p = q := by
  apply List.ext_getElem
  · exact hp.trans hq.symm
  · intro i hi hj
    have hm : i+1 ∈ masks d := List.mem_map.mpr
      ⟨i,List.mem_range.mpr (by omega),rfl⟩
    obtain ⟨T,hT⟩ := supportMask_surj d hd (i+1) hm
    have he := congrFun h T
    change capacity p (supportMask d T) = capacity q (supportMask d T) at he
    rw [hT] at he
    simpa [capacity,hi,hj] using he

/-- A raw age on the actual support domain can always be encoded
back into a table. The default is used only outside valid masks. -/
noncomputable def ageEntry (d : Nat) (F : Support d → Nat) (m : Nat) : Nat := by
  classical
  exact if h : ∃ T : Support d, supportMask d T = m
    then F (Classical.choose h) else 0

noncomputable def encodeAge (d : Nat) (F : Support d → Nat) : Profile :=
  (masks d).map (ageEntry d F)

theorem encodeAge_length (d : Nat) (F : Support d → Nat) :
    (encodeAge d F).length = 2^d-1 := by
  simp [encodeAge,masks]

theorem readAge_encodeAge (d : Nat) (hd : d ≤ 3) (F : Support d → Nat) :
    readAge d (encodeAge d F) = F := by
  classical
  funext T
  unfold readAge encodeAge
  rw [capacity_map_masks d hd _ _ (supportMask_mem d hd T)]
  unfold ageEntry
  have h : ∃ U : Support d, supportMask d U = supportMask d T := ⟨T,rfl⟩
  rw [dif_pos h]
  exact congrArg F (supportMask_injective d hd _ _ (Classical.choose_spec h))

theorem readAge_bounds (d : Nat) (hd : d ≤ 3) (p : Profile)
    (hp : p.length = 2^d-1) (hBounds : ∀ a ∈ p, 1 ≤ a ∧ a ≤ 3) :
    ∀ T : Support d, 1 ≤ readAge d p T ∧ readAge d p T ≤ 3 := by
  intro T
  obtain ⟨i,hi,hEq⟩ := List.mem_map.mp (supportMask_mem d hd T)
  have hiP : i < p.length := by rw [hp]; exact List.mem_range.mp hi
  have hh := hBounds p[i] (List.getElem_mem hiP)
  change 1 ≤ capacity p (supportMask d T) ∧ capacity p (supportMask d T) ≤ 3
  rw [← hEq]
  simpa [capacity,hiP] using hh

/-- Canonical positive finite tables are EXACTLY the genuine
positive normalized integer graph ages of the same labelled width. -/
theorem readAge_isAge_iff (d : Nat) (hd : d ≤ 3) (p : Profile)
    (hp : p.length = 2^d-1) (hBounds : ∀ a ∈ p, 1 ≤ a ∧ a ≤ 3) :
    IsIntegerGraphAge d 4 (readAge d p) ↔ canonical d p = p := by
  constructor
  · intro h
    apply readAge_injective_of_length d hd _ _ (canonical_length d p) hp
    rw [readAge_canonical d hd,integerGraphAgeCanonical_fixed_of_age d 4 _ h]
  · intro h
    have hOne : AgeLe (fun _ => 1) (readAge d p) :=
      fun T => (readAge_bounds d hd p hp hBounds T).1
    have ha := integerGraphAgeCanonical_is_age d 4 (readAge d p) (fun _ => 1)
      (integerGraphAge_const_one_is_age d 4 (by decide)) hOne
    rw [← readAge_canonical d hd p,h] at ha
    exact ha

theorem legal_readAge (s : State) (h : Legal s) :
    IsIntegerGraphAge s.width 4 (readAge s.width s.age) := by
  have hd : s.width ≤ 3 := by have hh := h.1; omega
  exact (readAge_isAge_iff s.width hd s.age h.2.1 h.2.2.1).mpr h.2.2.2

end Kk.IndependentSmall
