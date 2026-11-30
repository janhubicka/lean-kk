import Kk.IndependentSmallMachine

/-!
# Kernel-checkable count certificate for the ordered independent histories

The finite table is a proposed closed set of recurrence rows, not a
precomputed successor relation. Every local check recomputes all
outgoing edges from their full integer multiplicity constraints.
-/

namespace Kk.IndependentSmall

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def rows0 : Certificate := [
  (⟨0, 0, []⟩, 1),
  (⟨0, 1, []⟩, 0),
  (⟨0, 2, []⟩, 0),
  (⟨1, 0, [1]⟩, 1),
  (⟨1, 0, [2]⟩, 1),
  (⟨1, 0, [3]⟩, 1),
  (⟨1, 1, [1]⟩, 2),
  (⟨1, 1, [2]⟩, 8)
]

def rows1 : Certificate := [
  (⟨1, 1, [3]⟩, 24),
  (⟨1, 2, [1]⟩, 16),
  (⟨1, 2, [2]⟩, 1340),
  (⟨1, 2, [3]⟩, 120487),
  (⟨2, 0, [1, 1, 1]⟩, 2),
  (⟨2, 0, [1, 1, 2]⟩, 2),
  (⟨2, 0, [1, 2, 2]⟩, 3),
  (⟨2, 0, [1, 2, 3]⟩, 3)
]

def rows2 : Certificate := [
  (⟨2, 0, [2, 1, 2]⟩, 3),
  (⟨2, 0, [2, 1, 3]⟩, 3),
  (⟨2, 0, [2, 2, 2]⟩, 6),
  (⟨2, 0, [2, 2, 3]⟩, 12),
  (⟨2, 0, [3, 1, 3]⟩, 4),
  (⟨2, 0, [3, 2, 3]⟩, 16),
  (⟨2, 1, [1, 1, 1]⟩, 16),
  (⟨2, 1, [1, 1, 2]⟩, 48)
]

def rows3 : Certificate := [
  (⟨2, 1, [1, 2, 2]⟩, 224),
  (⟨2, 1, [1, 2, 3]⟩, 1324),
  (⟨2, 1, [2, 1, 2]⟩, 224),
  (⟨2, 1, [2, 1, 3]⟩, 1324),
  (⟨2, 1, [2, 2, 2]⟩, 1324),
  (⟨2, 1, [2, 2, 3]⟩, 25492),
  (⟨2, 1, [3, 1, 3]⟩, 7489),
  (⟨2, 1, [3, 2, 3]⟩, 119147)
]

def rows4 : Certificate := [
  (⟨3, 0, [1, 1, 1, 1, 1, 1, 1]⟩, 6),
  (⟨3, 0, [1, 1, 1, 1, 1, 2, 2]⟩, 8),
  (⟨3, 0, [1, 1, 1, 1, 2, 1, 2]⟩, 8),
  (⟨3, 0, [1, 1, 1, 1, 2, 2, 2]⟩, 16),
  (⟨3, 0, [1, 1, 1, 2, 2, 2, 2]⟩, 22),
  (⟨3, 0, [1, 1, 1, 2, 2, 3, 3]⟩, 25),
  (⟨3, 0, [1, 1, 1, 2, 3, 2, 3]⟩, 25),
  (⟨3, 0, [1, 1, 1, 2, 3, 3, 3]⟩, 50)
]

def rows5 : Certificate := [
  (⟨3, 0, [1, 1, 2, 1, 1, 1, 2]⟩, 8),
  (⟨3, 0, [1, 1, 2, 1, 1, 2, 2]⟩, 16),
  (⟨3, 0, [1, 1, 2, 1, 2, 1, 2]⟩, 16),
  (⟨3, 0, [1, 1, 2, 1, 2, 2, 2]⟩, 48),
  (⟨3, 0, [1, 1, 2, 1, 2, 2, 3]⟩, 48),
  (⟨3, 0, [1, 1, 2, 2, 2, 2, 2]⟩, 70),
  (⟨3, 0, [1, 1, 2, 2, 2, 2, 3]⟩, 118),
  (⟨3, 0, [1, 1, 2, 2, 2, 3, 3]⟩, 143)
]

def rows6 : Certificate := [
  (⟨3, 0, [1, 1, 2, 2, 3, 2, 3]⟩, 143),
  (⟨3, 0, [1, 1, 2, 2, 3, 3, 3]⟩, 336),
  (⟨3, 0, [1, 2, 2, 1, 1, 2, 2]⟩, 22),
  (⟨3, 0, [1, 2, 2, 1, 1, 3, 3]⟩, 25),
  (⟨3, 0, [1, 2, 2, 1, 2, 2, 2]⟩, 70),
  (⟨3, 0, [1, 2, 2, 1, 2, 2, 3]⟩, 118),
  (⟨3, 0, [1, 2, 2, 1, 2, 3, 3]⟩, 143),
  (⟨3, 0, [1, 2, 2, 2, 2, 2, 2]⟩, 146)
]

def rows7 : Certificate := [
  (⟨3, 0, [1, 2, 2, 2, 2, 2, 3]⟩, 382),
  (⟨3, 0, [1, 2, 2, 2, 2, 3, 3]⟩, 680),
  (⟨3, 0, [1, 2, 2, 2, 3, 2, 3]⟩, 525),
  (⟨3, 0, [1, 2, 2, 2, 3, 3, 3]⟩, 1541),
  (⟨3, 0, [1, 2, 3, 1, 1, 2, 3]⟩, 25),
  (⟨3, 0, [1, 2, 3, 1, 1, 3, 3]⟩, 50),
  (⟨3, 0, [1, 2, 3, 1, 2, 2, 3]⟩, 143),
  (⟨3, 0, [1, 2, 3, 1, 2, 3, 3]⟩, 336)
]

def rows8 : Certificate := [
  (⟨3, 0, [1, 2, 3, 2, 2, 2, 3]⟩, 525),
  (⟨3, 0, [1, 2, 3, 2, 2, 3, 3]⟩, 1541),
  (⟨3, 0, [1, 2, 3, 2, 3, 2, 3]⟩, 1050),
  (⟨3, 0, [1, 2, 3, 2, 3, 3, 3]⟩, 4132),
  (⟨3, 0, [2, 1, 2, 1, 2, 1, 2]⟩, 22),
  (⟨3, 0, [2, 1, 2, 1, 2, 2, 2]⟩, 70),
  (⟨3, 0, [2, 1, 2, 1, 2, 2, 3]⟩, 118),
  (⟨3, 0, [2, 1, 2, 1, 3, 1, 3]⟩, 25)
]

def rows9 : Certificate := [
  (⟨3, 0, [2, 1, 2, 1, 3, 2, 3]⟩, 143),
  (⟨3, 0, [2, 1, 2, 2, 2, 2, 2]⟩, 146),
  (⟨3, 0, [2, 1, 2, 2, 2, 2, 3]⟩, 382),
  (⟨3, 0, [2, 1, 2, 2, 2, 3, 3]⟩, 525),
  (⟨3, 0, [2, 1, 2, 2, 3, 2, 3]⟩, 680),
  (⟨3, 0, [2, 1, 2, 2, 3, 3, 3]⟩, 1541),
  (⟨3, 0, [2, 1, 3, 1, 2, 1, 3]⟩, 25),
  (⟨3, 0, [2, 1, 3, 1, 2, 2, 3]⟩, 143)
]

def rows10 : Certificate := [
  (⟨3, 0, [2, 1, 3, 1, 3, 1, 3]⟩, 50),
  (⟨3, 0, [2, 1, 3, 1, 3, 2, 3]⟩, 336),
  (⟨3, 0, [2, 1, 3, 2, 2, 2, 3]⟩, 525),
  (⟨3, 0, [2, 1, 3, 2, 2, 3, 3]⟩, 1050),
  (⟨3, 0, [2, 1, 3, 2, 3, 2, 3]⟩, 1541),
  (⟨3, 0, [2, 1, 3, 2, 3, 3, 3]⟩, 4132),
  (⟨3, 0, [2, 2, 2, 1, 2, 2, 2]⟩, 146),
  (⟨3, 0, [2, 2, 2, 1, 2, 2, 3]⟩, 382)
]

def rows11 : Certificate := [
  (⟨3, 0, [2, 2, 2, 1, 2, 3, 3]⟩, 525),
  (⟨3, 0, [2, 2, 2, 1, 3, 2, 3]⟩, 525),
  (⟨3, 0, [2, 2, 2, 1, 3, 3, 3]⟩, 1050),
  (⟨3, 0, [2, 2, 2, 2, 2, 2, 2]⟩, 438),
  (⟨3, 0, [2, 2, 2, 2, 2, 2, 3]⟩, 1584),
  (⟨3, 0, [2, 2, 2, 2, 2, 3, 3]⟩, 3314),
  (⟨3, 0, [2, 2, 2, 2, 3, 2, 3]⟩, 3314),
  (⟨3, 0, [2, 2, 2, 2, 3, 3, 3]⟩, 10760)
]

def rows12 : Certificate := [
  (⟨3, 0, [2, 2, 3, 1, 2, 2, 3]⟩, 680),
  (⟨3, 0, [2, 2, 3, 1, 2, 3, 3]⟩, 1541),
  (⟨3, 0, [2, 2, 3, 1, 3, 2, 3]⟩, 1541),
  (⟨3, 0, [2, 2, 3, 1, 3, 3, 3]⟩, 4132),
  (⟨3, 0, [2, 2, 3, 2, 2, 2, 3]⟩, 3314),
  (⟨3, 0, [2, 2, 3, 2, 2, 3, 3]⟩, 10760),
  (⟨3, 0, [2, 2, 3, 2, 3, 2, 3]⟩, 10760),
  (⟨3, 0, [2, 2, 3, 2, 3, 3, 3]⟩, 44676)
]

def rows13 : Certificate := [
  (⟨3, 0, [3, 1, 3, 1, 3, 1, 3]⟩, 58),
  (⟨3, 0, [3, 1, 3, 1, 3, 2, 3]⟩, 394),
  (⟨3, 0, [3, 1, 3, 2, 3, 2, 3]⟩, 1951),
  (⟨3, 0, [3, 1, 3, 2, 3, 3, 3]⟩, 6083),
  (⟨3, 0, [3, 2, 3, 1, 3, 2, 3]⟩, 1951),
  (⟨3, 0, [3, 2, 3, 1, 3, 3, 3]⟩, 6083),
  (⟨3, 0, [3, 2, 3, 2, 3, 2, 3]⟩, 14662),
  (⟨3, 0, [3, 2, 3, 2, 3, 3, 3]⟩, 71504)
]

def tripleCertificate : Certificate :=
  rows0 ++
  rows1 ++
  rows2 ++
  rows3 ++
  rows4 ++
  rows5 ++
  rows6 ++
  rows7 ++
  rows8 ++
  rows9 ++
  rows10 ++
  rows11 ++
  rows12 ++
  rows13

private theorem rows0_good : ∀ s ∈ states rows0, RowGood tripleCertificate s := by
  have hc : (states rows0).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows1_good : ∀ s ∈ states rows1, RowGood tripleCertificate s := by
  have hc : (states rows1).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows2_good : ∀ s ∈ states rows2, RowGood tripleCertificate s := by
  have hc : (states rows2).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows3_good : ∀ s ∈ states rows3, RowGood tripleCertificate s := by
  have hc : (states rows3).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows4_good : ∀ s ∈ states rows4, RowGood tripleCertificate s := by
  have hc : (states rows4).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows5_good : ∀ s ∈ states rows5, RowGood tripleCertificate s := by
  have hc : (states rows5).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows6_good : ∀ s ∈ states rows6, RowGood tripleCertificate s := by
  have hc : (states rows6).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows7_good : ∀ s ∈ states rows7, RowGood tripleCertificate s := by
  have hc : (states rows7).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows8_good : ∀ s ∈ states rows8, RowGood tripleCertificate s := by
  have hc : (states rows8).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows9_good : ∀ s ∈ states rows9, RowGood tripleCertificate s := by
  have hc : (states rows9).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows10_good : ∀ s ∈ states rows10, RowGood tripleCertificate s := by
  have hc : (states rows10).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows11_good : ∀ s ∈ states rows11, RowGood tripleCertificate s := by
  have hc : (states rows11).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows12_good : ∀ s ∈ states rows12, RowGood tripleCertificate s := by
  have hc : (states rows12).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows13_good : ∀ s ∈ states rows13, RowGood tripleCertificate s := by
  have hc : (states rows13).all (rowCheck tripleCertificate) = true := by decide
  intro s hs
  exact (rowCheck_iff tripleCertificate s).mp (List.all_eq_true.mp hc s hs)

private theorem rows_append_good (a b : Certificate)
    (ha : ∀ s ∈ states a, RowGood tripleCertificate s)
    (hb : ∀ s ∈ states b, RowGood tripleCertificate s) :
    ∀ s ∈ states (a ++ b), RowGood tripleCertificate s := by
  intro s hs
  have hmem : s ∈ states a ++ states b := by
    simpa only [states,List.map_append] using hs
  rcases List.mem_append.mp hmem with h | h
  · exact ha s h
  · exact hb s h

/-- The finite certificate is closed and satisfies the exact recurrence.
The chunks keep the kernel proof independent of one huge reduction. -/
theorem tripleCertificate_good : Good tripleCertificate := by
  show ∀ s ∈ states tripleCertificate, RowGood tripleCertificate s
  exact rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows_append_good _ _ (rows0_good) rows1_good) rows2_good) rows3_good) rows4_good) rows5_good) rows6_good) rows7_good) rows8_good) rows9_good) rows10_good) rows11_good) rows12_good) rows13_good

theorem initial1_in_certificate : initial 1 ∈ states tripleCertificate :=
  (statePresent_iff tripleCertificate (initial 1)).mp (by decide)

/-- Cardinality of the complete unbounded history language, with no
assumed history-length bound or supplied successor list. -/
theorem independent1_history_card :
    @Fintype.card (History (initial 1))
      (historyFintype tripleCertificate tripleCertificate_good (initial 1) initial1_in_certificate) =
      1 := by
  rw [history_card_eq_lookup]
  decide

theorem initial2_in_certificate : initial 2 ∈ states tripleCertificate :=
  (statePresent_iff tripleCertificate (initial 2)).mp (by decide)

/-- Cardinality of the complete unbounded history language, with no
assumed history-length bound or supplied successor list. -/
theorem independent2_history_card :
    @Fintype.card (History (initial 2))
      (historyFintype tripleCertificate tripleCertificate_good (initial 2) initial2_in_certificate) =
      24 := by
  rw [history_card_eq_lookup]
  decide

theorem initial3_in_certificate : initial 3 ∈ states tripleCertificate :=
  (statePresent_iff tripleCertificate (initial 3)).mp (by decide)

/-- Cardinality of the complete unbounded history language, with no
assumed history-length bound or supplied successor list. -/
theorem independent3_history_card :
    @Fintype.card (History (initial 3))
      (historyFintype tripleCertificate tripleCertificate_good (initial 3) initial3_in_certificate) =
      120487 := by
  rw [history_card_eq_lookup]
  decide

theorem independent3_split_subtotals :
    lookup tripleCertificate ⟨2,1,splitProfile 1 [3] 0⟩ = 119147 ∧
    lookup tripleCertificate ⟨2,1,splitProfile 1 [2] 0⟩ = 1324 ∧
    lookup tripleCertificate ⟨2,1,splitProfile 1 [1] 0⟩ = 16 := by
  decide

theorem independent2_split_subtotals :
    lookup tripleCertificate ⟨2,0,splitProfile 1 [3] 0⟩ = 16 ∧
    lookup tripleCertificate ⟨2,0,splitProfile 1 [2] 0⟩ = 6 ∧
    lookup tripleCertificate ⟨2,0,splitProfile 1 [1] 0⟩ = 2 := by
  decide

end Kk.IndependentSmall
