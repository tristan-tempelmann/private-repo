import Mathlib
import PEqualNP.Defs

-- Incidence counting adapted from upstream Outside/R_meta_4704_1.lean.
namespace PEqualNP.Outside.L_meta_4704_helpers

open PEqualNP.HeptadCover

lemma incidence_card (q N : ℕ) (S : Fin N → Finset (Fin N))
    (hcard : ∀ l : Fin N, (S l).card = q + 1) :
    (incidences S).card = N * (q + 1) := by
  have hinc : (incidences S).card = N * (q + 1) := by
    have heq : incidences S = Finset.univ.biUnion (fun l : Fin N => (S l).image (fun p => (p, l))) := by
      ext pl
      rcases pl with ⟨p, l⟩
      change (p, l) ∈ Finset.univ.filter (fun x : Fin N × Fin N => x.1 ∈ S x.2) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro hp
        exact ⟨l, p, hp, rfl, rfl⟩
      · rintro ⟨l', p', hp', rfl, rfl⟩
        exact hp'
    rw [heq, Finset.card_biUnion]
    · have hsum : (Finset.univ.sum fun l : Fin N => ((S l).image (fun p => (p, l))).card) =
          Finset.univ.sum fun _ : Fin N => q + 1 := by
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hcard l]
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro l1 _ l2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro pl hmem1 hmem2
      rcases Finset.mem_image.mp hmem1 with ⟨p1, _, rfl⟩
      rcases Finset.mem_image.mp hmem2 with ⟨p2, _, hmem2'⟩
      exact hne (Prod.mk.inj hmem2').2.symm
  exact hinc

end PEqualNP.Outside.L_meta_4704_helpers

theorem PEqualNP.Outside.L_meta_4704 : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), (200 : ℕ) ≤ x1 → x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) → (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) → (∀ (x8 x9 : Fin x2), x8 ≠ x9 → ∃! x11 : Fin x2, x8 ∈ x3 x11 ∧ x9 ∈ x3 x11) → PEqualNP.TopForm.IsAO2 (x2 + x2) x4 → ¬PEqualNP.ReadK.IsReadK (x2 + x2) x4 (2 : ℕ) → x4.output < x2 + x2 + x4.size → PEqualNP.GenericRejection.RightOnIncidentPairs x3 x4 → (∀ (x13 x14 : Finset (Fin x2)), x14.card ≤ x1 → PEqualNP.GenericRejection.IsFalseInput x3 x13 x14 → x4.eval (PEqualNP.GenericRejection.incidenceInput x13 x14) = Bool.false) → (∀ (x14 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsAO2 (x2 + x2) x14 → x14.output < x2 + x2 + x14.size → (∀ (x17 x18 : Finset (Fin x2)), x14.eval (PEqualNP.GenericRejection.incidenceInput x17 x18) = x4.eval (PEqualNP.GenericRejection.incidenceInput x17 x18)) → x4.size ≤ x14.size) → x2 * x1 ≤ (100 : ℕ) * x4.size) := by
  sorry
