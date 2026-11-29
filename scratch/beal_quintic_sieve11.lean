import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


-- Lemma lane: quintic sieve at 11 for 4 v^5 = u^10 + 3 t^2
-- (the factored family from Anthial's Beal (3,3,5) reduction chain).

private theorem fact11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem three_ne_zero_11 : (3 : ZMod 11) ≠ 0 := by
  haveI := fact11
  decide

private theorem m5_eq_6_11 : ((-5 : ℤ) : ZMod 11) = (6 : ZMod 11) := by
  haveI := fact11
  decide

/-- 2 is not a square mod 11. -/
private theorem two_not_square11 : ¬ ∃ t : ZMod 11, t ^ 2 = 2 := by
  intro h
  obtain ⟨t, ht⟩ := h
  have h1 : ∀ x : ZMod 11, x ^ 2 ≠ 2 := by
    intro x
    fin_cases x
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  exact h1 t ht

/-- Quintic sieve at 11: solutions of 4 v^5 = u^10 + 3 t^2 in ZMod 11 with
u ≠ 0 and v ≠ 0 force v^5 = 1 and t^2 = 1. -/
theorem quintic_sieve11 (u v t : ZMod 11)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (4 : ZMod 11) * v ^ 5 = u ^ 10 + (3 : ZMod 11) * t ^ 2) :
    v ^ 5 = 1 ∧ t ^ 2 = 1 := by
  haveI := fact11
  have hu10 : u ^ 10 = 1 := by
    have h1 : u ^ (11 - 1) = 1 := ZMod.pow_card_sub_one_eq_one (p := 11) hu
    norm_num at h1
    exact h1
  have hv10 : v ^ 10 = 1 := by
    have h1 : v ^ (11 - 1) = 1 := ZMod.pow_card_sub_one_eq_one (p := 11) hv
    norm_num at h1
    exact h1
  have h5 : v ^ 5 = 1 ∨ v ^ 5 = -1 := by
    have h1 : (v ^ 5) ^ 2 = (1 : ZMod 11) ^ 2 := by
      calc (v ^ 5) ^ 2 = v ^ 10 := by ring
        _ = 1 := hv10
        _ = (1 : ZMod 11) ^ 2 := by norm_num
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  have hcubic : (4 : ZMod 11) * v ^ 5 = 1 + (3 : ZMod 11) * t ^ 2 := by
    rw [← hu10]
    exact h
  rcases h5 with h5 | h5
  · refine ⟨h5, ?_⟩
    have h3v : (4 : ZMod 11) * 1 - 1 = (3 : ZMod 11) := by
      push_cast
      ring
    have h3 : (3 : ZMod 11) * t ^ 2 = 3 := by
      calc (3 : ZMod 11) * t ^ 2 = (1 + (3 : ZMod 11) * t ^ 2) - 1 := by ring
        _ = 4 * v ^ 5 - 1 := by rw [← hcubic]
        _ = 4 * 1 - 1 := by rw [h5]
        _ = 3 := h3v
    have h5e : (3 : ZMod 11) * t ^ 2 = (3 : ZMod 11) * 1 := by
      rw [h3]
      norm_num
    have h4 : t ^ 2 = 1 := mul_left_cancel₀ three_ne_zero_11 h5e
    exact h4
  · exfalso
    have h6v : (4 : ZMod 11) * (-1) - 1 = (6 : ZMod 11) := by
      have h1 : ((-5 : ℤ) : ZMod 11) = (4 : ZMod 11) * (-1) - 1 := by
        push_cast
        ring
      have h2 : ((-5 : ℤ) : ZMod 11) = (6 : ZMod 11) := m5_eq_6_11
      exact h1.symm.trans h2
    have h3 : (3 : ZMod 11) * t ^ 2 = 6 := by
      calc (3 : ZMod 11) * t ^ 2 = (1 + (3 : ZMod 11) * t ^ 2) - 1 := by ring
        _ = 4 * v ^ 5 - 1 := by rw [← hcubic]
        _ = 4 * (-1) - 1 := by rw [h5]
        _ = 6 := h6v
    have h5e : (3 : ZMod 11) * t ^ 2 = (3 : ZMod 11) * 2 := by
      rw [h3]
      norm_num
    have h4 : t ^ 2 = 2 := mul_left_cancel₀ three_ne_zero_11 h5e
    exact two_not_square11 ⟨t, h4⟩

/-- Division form: natural solutions of 4 v^5 = u^10 + 3 t^2 with 11 ∤ u,
11 ∤ v force v^5 ≡ 1 and t^2 ≡ 1 (mod 11); in particular 11 ∤ t. -/
theorem quintic_sieve11_nat (u v t : ℕ)
    (h : 4 * v ^ 5 = u ^ 10 + 3 * t ^ 2)
    (hu : ¬ (11 : ℕ) ∣ u) (hv : ¬ (11 : ℕ) ∣ v) :
    (v : ZMod 11) ^ 5 = 1 ∧ (t : ZMod 11) ^ 2 = 1 := by
  haveI := fact11
  have huc : (u : ZMod 11) ≠ 0 := by
    intro h0
    have hc11 : (11 : ℕ) ∣ u := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact h0
    exact hu hc11
  have hvc : (v : ZMod 11) ≠ 0 := by
    intro h0
    have hc11 : (11 : ℕ) ∣ v := by
      rw [← ZMod.natCast_eq_zero_iff]
      exact h0
    exact hv hc11
  have hc : (4 : ZMod 11) * (v : ZMod 11) ^ 5 =
      (u : ZMod 11) ^ 10 + (3 : ZMod 11) * (t : ZMod 11) ^ 2 := by
    simpa using congrArg (fun x : ℕ => (x : ZMod 11)) h
  exact quintic_sieve11 u v t huc hvc hc
