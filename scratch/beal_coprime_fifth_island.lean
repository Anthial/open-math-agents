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


-- island: coprime factors of a fifth power are fifth powers
theorem island5 (a b z : ℕ) (hab : a.Coprime b) (hz : a ≠ 0) (hb : b ≠ 0)
    (h : a * b = z ^ 5) : ∃ u v : ℕ, a = u ^ 5 ∧ b = v ^ 5 := by
  have hf : a.factorization + b.factorization = 5 • z.factorization := by
    rw [← Nat.factorization_mul hz hb, h, Nat.factorization_pow]
  have hsum : ∀ p : ℕ, a.factorization p + b.factorization p = 5 * z.factorization p := by
    intro p
    have h1 : (a.factorization + b.factorization) p = (5 • z.factorization) p :=
      congrFun (congrArg DFunLike.coe hf) p
    simpa [Pi.add_apply, nsmul_eq_mul] using h1
  have hprime_dvd : ∀ p : ℕ, a.factorization p ≠ 0 → p.Prime ∧ p ∣ a := by
    intro p hp
    have h1 : ¬(¬p.Prime ∨ ¬p ∣ a ∨ a = 0) :=
      fun hcon => hp ((Nat.factorization_eq_zero_iff (n := a) (p := p)).mpr hcon)
    have h2 : p.Prime := by
      by_contra hq
      exact h1 (Or.inl hq)
    have h3 : p ∣ a := by
      by_contra hq
      exact h1 (Or.inr (Or.inl hq))
    exact ⟨h2, h3⟩
  have hleA : ∀ p : ℕ, p ^ a.factorization p ∣ a := by
    intro p
    by_cases he0 : a.factorization p = 0
    · simp [he0]
    have hmem : p ∈ a.factorization.support := by
      rw [Finsupp.mem_support_iff]
      exact he0
    refine Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ a.factorization q) hmem) ?_
    refine dvd_of_eq ?_
    rw [← Finsupp.prod_of_support_subset (f := a.factorization)
      (subset_refl _ : (a.factorization).support ⊆ a.factorization.support)
      (g := fun x y => x ^ y) (s := a.factorization.support) (by intro i hi; simp)]
    exact Nat.prod_factorization_pow_eq_self hz
  have hleB : ∀ p : ℕ, p ^ b.factorization p ∣ b := by
    intro p
    by_cases he0 : b.factorization p = 0
    · simp [he0]
    have hmem : p ∈ b.factorization.support := by
      rw [Finsupp.mem_support_iff]
      exact he0
    refine Nat.dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ b.factorization q) hmem) ?_
    refine dvd_of_eq ?_
    rw [← Finsupp.prod_of_support_subset (f := b.factorization)
      (subset_refl _ : (b.factorization).support ⊆ b.factorization.support)
      (g := fun x y => x ^ y) (s := b.factorization.support) (by intro i hi; simp)]
    exact Nat.prod_factorization_pow_eq_self hb
  have hmin : ∀ p : ℕ, min (a.factorization p) (b.factorization p) = 0 := by
    intro p
    have h1 : p ^ min (a.factorization p) (b.factorization p) ∣ Nat.gcd a b := by
      refine Nat.dvd_gcd ?_ ?_
      · calc p ^ min (a.factorization p) (b.factorization p) ∣ p ^ a.factorization p :=
            pow_dvd_pow _ (Nat.min_le_left _ _)
        _ ∣ a := hleA p
      · calc p ^ min (a.factorization p) (b.factorization p) ∣ p ^ b.factorization p :=
            pow_dvd_pow _ (Nat.min_le_right _ _)
        _ ∣ b := hleB p
    rw [hab] at h1
    have h2 : p ^ min (a.factorization p) (b.factorization p) = 1 := Nat.dvd_one.mp h1
    by_cases hm0 : min (a.factorization p) (b.factorization p) = 0
    · exact hm0
    · have h3 : p = 1 ∨ min (a.factorization p) (b.factorization p) = 0 := Nat.pow_eq_one.mp h2
      rcases h3 with h3 | h3
      · exfalso
        have h4 : a.factorization p ≠ 0 := by
          intro h5
          have h6 : min (a.factorization p) (b.factorization p) = 0 := by
            simp [h5]
          exact hm0 h6
        obtain ⟨hp, _⟩ := hprime_dvd p h4
        have h7 : p ≠ 1 := hp.ne_one
        exact h7 h3
      · exact absurd h3 hm0
  have hexp : ∀ p : ℕ, 5 ∣ a.factorization p := by
    intro p
    rcases Nat.min_eq_zero_iff.mp (hmin p) with ha | hb0
    · simp [ha]
    · have := hsum p
      omega
  have hexpb : ∀ p : ℕ, 5 ∣ b.factorization p := by
    intro p
    have hmin' : min (b.factorization p) (a.factorization p) = 0 := by
      rw [Nat.min_comm]
      exact hmin p
    rcases Nat.min_eq_zero_iff.mp hmin' with hb0 | ha
    · simp [hb0]
    · have := hsum p
      omega
  refine ⟨a.factorization.support.prod fun q => q ^ (a.factorization q / 5),
    b.factorization.support.prod fun q => q ^ (b.factorization q / 5), ?_, ?_⟩
  · have ha : a.factorization.support.prod (fun q => q ^ a.factorization q) = a := by
      rw [← Finsupp.prod_of_support_subset (f := a.factorization)
        (subset_refl _ : (a.factorization).support ⊆ a.factorization.support)
        (g := fun x y => x ^ y) (s := a.factorization.support) (by intro i hi; simp)]
      exact Nat.prod_factorization_pow_eq_self hz
    calc a = a.factorization.support.prod fun q => q ^ a.factorization q := ha.symm
      _ = a.factorization.support.prod fun q => (q ^ (a.factorization q / 5)) ^ 5 := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have h0 : (a.factorization q / 5) * 5 = a.factorization q := by
          rw [Nat.mul_comm, Nat.mul_div_cancel' (hexp q)]
        have h5e : q ^ (a.factorization q / 5 * 5) = (q ^ (a.factorization q / 5)) ^ 5 :=
          pow_mul q (a.factorization q / 5) 5
        exact ((congrArg (fun x => q ^ x) h0).symm).trans h5e
      _ = (a.factorization.support.prod fun q => q ^ (a.factorization q / 5)) ^ 5 :=
        (Finset.prod_pow (s := a.factorization.support) (n := 5)
          (f := fun q => q ^ (a.factorization q / 5)))
  · have hb' : b.factorization.support.prod (fun q => q ^ b.factorization q) = b := by
      rw [← Finsupp.prod_of_support_subset (f := b.factorization)
        (subset_refl _ : (b.factorization).support ⊆ b.factorization.support)
        (g := fun x y => x ^ y) (s := b.factorization.support) (by intro i hi; simp)]
      exact Nat.prod_factorization_pow_eq_self hb
    calc b = b.factorization.support.prod fun q => q ^ b.factorization q := hb'.symm
      _ = b.factorization.support.prod fun q => (q ^ (b.factorization q / 5)) ^ 5 := by
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have h0 : (b.factorization q / 5) * 5 = b.factorization q := by
          rw [Nat.mul_comm, Nat.mul_div_cancel' (hexpb q)]
        have h5e : q ^ (b.factorization q / 5 * 5) = (q ^ (b.factorization q / 5)) ^ 5 :=
          pow_mul q (b.factorization q / 5) 5
        exact ((congrArg (fun x => q ^ x) h0).symm).trans h5e
      _ = (b.factorization.support.prod fun q => q ^ (b.factorization q / 5)) ^ 5 :=
        (Finset.prod_pow (s := b.factorization.support) (n := 5)
          (f := fun q => q ^ (b.factorization q / 5)))
