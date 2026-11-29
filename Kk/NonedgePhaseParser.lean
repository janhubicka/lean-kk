import Kk.NonedgeTraceAssembly
import Kk.NonedgeDiaryBlock
import Mathlib.Tactic

/-!
# Assemble the actual unary/pair phase transitions

The parser state is read from a unary capacity and a two-class age
profile at each boundary. The three distinguished event indices
are the split, the first code, and the final code. The state does
not contain an extra cap terminal. Only a genuine age change or
one of these three events receives a visible label.
-/

namespace Kk.NonedgeHistory

def phaseState (unary : Nat → Rank) (pair : Nat → Bounds)
    (s c d k : Nat) : State :=
  if k ≤ s then .beforeSplit (unary k)
  else if k ≤ c then .pair (pair k)
  else if k ≤ d then .afterCode (unary k)
  else .done

def phaseEvent (unary : Nat → Rank) (pair : Nat → Bounds)
    (s c d : Nat) (leftFirst : Bool) (k : Nat) : Option Event :=
  if k = s then some .split
  else if k = c then some (if leftFirst then .codeLeft else .codeRight)
  else if k = d then some .codeLast
  else if k < s ∨ (c < k ∧ k < d) then
    if unary k = unary (k+1) then none else some (.lowerOne (unary (k+1)))
  else if s < k ∧ k < c then
    if pair k = pair (k+1) then none else some (.lowerPair (pair (k+1)))
  else none

theorem phaseState_initial (unary : Nat → Rank) (pair : Nat → Bounds)
    (s c d : Nat) (h : unary 0 = 2) :
    phaseState unary pair s c d 0 = initialState := by
  simp [phaseState,initialState,h]

theorem phaseState_done (unary : Nat → Rank) (pair : Nat → Bounds)
    (s c d : Nat) (hsc : s < c) (hcd : c < d) :
    phaseState unary pair s c d (d+1) = .done := by
  simp [phaseState,show ¬ d+1 ≤ s by omega,show ¬ d+1 ≤ c by omega]

theorem phaseEvent_step (unary : Nat → Rank) (pair : Nat → Bounds)
    (s c d : Nat) (leftFirst : Bool)
    (hsc : s < c) (hcd : c < d)
    (hUnary : ∀ k, k < s ∨ (c < k ∧ k < d) →
      unary (k+1) = unary k ∨ capacity (unary (k+1))+1 = capacity (unary k))
    (hSplit : pair (s+1) = splitProfile (unary s))
    (hPair : ∀ k, s < k → k < c →
      pair (k+1) = pair k ∨ Covers (pair (k+1)) (pair k))
    (hCode : if leftFirst then
      IsProfile (pair c) ∧ leftCapacity (pair c) = 1 ∧
      jointCapacity (pair c) = rightCapacity (pair c) ∧ unary (c+1) = (pair c).2.1
      else IsProfile (pair c) ∧ rightCapacity (pair c) = 1 ∧
      jointCapacity (pair c) = leftCapacity (pair c) ∧ unary (c+1) = (pair c).1)
    (hLast : capacity (unary d) = 1)
    (k : Nat) (hk : k ≤ d) :
    StutteringStep (phaseState unary pair s c d k)
      (phaseState unary pair s c d (k+1)) (phaseEvent unary pair s c d leftFirst k) := by
  by_cases hs : k < s
  · have hState1 : phaseState unary pair s c d k = .beforeSplit (unary k) :=
      if_pos hs.le
    have hState2 : phaseState unary pair s c d (k+1) = .beforeSplit (unary (k+1)) :=
      if_pos (by omega)
    rw [hState1,hState2]
    have hLabel : phaseEvent unary pair s c d leftFirst k =
        (if unary k = unary (k+1) then none else some (.lowerOne (unary (k+1)))) := by
      simp [phaseEvent,show k ≠ s by omega,show k ≠ c by omega,show k ≠ d by omega,hs]
    rw [hLabel]
    rcases hUnary k (Or.inl hs) with he | he
    · simp [StutteringStep,he]
    · have hn : unary k ≠ unary (k+1) := by
        intro heq
        rw [heq] at he
        omega
      simp [StutteringStep,hn,next,he]
  · by_cases hs' : k = s
    · subst k
      have hState1 : phaseState unary pair s c d s = .beforeSplit (unary s) := if_pos le_rfl
      have hState2 : phaseState unary pair s c d (s+1) = .pair (pair (s+1)) := by
        simp [phaseState,show ¬ s+1 ≤ s by omega,show s+1 ≤ c by omega]
      rw [hState1,hState2]
      simp [phaseEvent,StutteringStep,next,hSplit]
    · by_cases hc : k < c
      · have hsk : s < k := by omega
        have hState1 : phaseState unary pair s c d k = .pair (pair k) := by
          simp [phaseState,show ¬ k ≤ s by omega,hc.le]
        have hState2 : phaseState unary pair s c d (k+1) = .pair (pair (k+1)) := by
          simp [phaseState,show ¬ k+1 ≤ s by omega,show k+1 ≤ c by omega]
        rw [hState1,hState2]
        have hLabel : phaseEvent unary pair s c d leftFirst k =
            (if pair k = pair (k+1) then none else some (.lowerPair (pair (k+1)))) := by
          simp [phaseEvent,hs',show k ≠ c by omega,show k ≠ d by omega,hs,
            show ¬ c < k by omega,hsk,hc]
        rw [hLabel]
        rcases hPair k hsk hc with he | he
        · simp [StutteringStep,he]
        · have hn : pair k ≠ pair (k+1) := he.2.2.2.1.symm
          simp [StutteringStep,hn,next,he]
      · by_cases hc' : k = c
        · subst k
          have hState1 : phaseState unary pair s c d c = .pair (pair c) := by
            simp [phaseState,show ¬ c ≤ s by omega]
          have hState2 : phaseState unary pair s c d (c+1) = .afterCode (unary (c+1)) := by
            simp [phaseState,show ¬ c+1 ≤ s by omega,show ¬ c+1 ≤ c by omega,
              show c+1 ≤ d by omega]
          rw [hState1,hState2]
          have hLabel : phaseEvent unary pair s c d leftFirst c =
              some (if leftFirst then .codeLeft else .codeRight) := by
            simp [phaseEvent,show c ≠ s by omega]
          rw [hLabel]
          cases leftFirst with
          | false =>
              simp only [Bool.false_eq_true,if_false] at hCode
              simp [StutteringStep,next,hCode.1,hCode.2.1,hCode.2.2.1,hCode.2.2.2]
          | true =>
              simp only [if_true] at hCode
              simp [StutteringStep,next,hCode.1,hCode.2.1,hCode.2.2.1,hCode.2.2.2]
        · by_cases hd : k < d
          · have hck : c < k := by omega
            have hState1 : phaseState unary pair s c d k = .afterCode (unary k) := by
              simp [phaseState,show ¬ k ≤ s by omega,show ¬ k ≤ c by omega,hd.le]
            have hState2 : phaseState unary pair s c d (k+1) = .afterCode (unary (k+1)) := by
              simp [phaseState,show ¬ k+1 ≤ s by omega,show ¬ k+1 ≤ c by omega,
                show k+1 ≤ d by omega]
            rw [hState1,hState2]
            have hLabel : phaseEvent unary pair s c d leftFirst k =
                (if unary k = unary (k+1) then none else some (.lowerOne (unary (k+1)))) := by
              simp [phaseEvent,hs',hc',show k ≠ d by omega,hs,hck,hd]
            rw [hLabel]
            rcases hUnary k (Or.inr ⟨hck,hd⟩) with he | he
            · simp [StutteringStep,he]
            · have hn : unary k ≠ unary (k+1) := by
                intro heq
                rw [heq] at he
                omega
              simp [StutteringStep,hn,next,he]
          · have he : k = d := by omega
            subst k
            have hState1 : phaseState unary pair s c d d = .afterCode (unary d) := by
              simp [phaseState,show ¬ d ≤ s by omega,show ¬ d ≤ c by omega]
            rw [hState1,phaseState_done unary pair s c d hsc hcd]
            simp [phaseEvent,show d ≠ s by omega,show d ≠ c by omega,
              StutteringStep,next,hLast]

theorem phaseEvents_accepted (unary : Nat → Rank) (pair : Nat → Bounds)
    (s c d : Nat) (leftFirst : Bool)
    (hsc : s < c) (hcd : c < d) (hStart : unary 0 = 2)
    (hUnary : ∀ k, k < s ∨ (c < k ∧ k < d) →
      unary (k+1) = unary k ∨ capacity (unary (k+1))+1 = capacity (unary k))
    (hSplit : pair (s+1) = splitProfile (unary s))
    (hPair : ∀ k, s < k → k < c →
      pair (k+1) = pair k ∨ Covers (pair (k+1)) (pair k))
    (hCode : if leftFirst then
      IsProfile (pair c) ∧ leftCapacity (pair c) = 1 ∧
      jointCapacity (pair c) = rightCapacity (pair c) ∧ unary (c+1) = (pair c).2.1
      else IsProfile (pair c) ∧ rightCapacity (pair c) = 1 ∧
      jointCapacity (pair c) = leftCapacity (pair c) ∧ unary (c+1) = (pair c).1)
    (hLast : capacity (unary d) = 1) :
    Accepts initialState (visibleEvents (phaseEvent unary pair s c d leftFirst) 0 (d+1)) := by
  rw [← phaseState_initial unary pair s c d hStart]
  apply accepts_visibleEvents (phaseState unary pair s c d)
  · simpa using phaseState_done unary pair s c d hsc hcd
  · intro j _ hj
    apply phaseEvent_step unary pair s c d leftFirst hsc hcd
      hUnary hSplit hPair hCode hLast
    omega

end Kk.NonedgeHistory
