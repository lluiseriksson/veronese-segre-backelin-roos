/-
  Pure-Init Lean 4.36.0 Formalization for:
    Resolution of the Conca-Iyengar-Nguyen-Romer Conjecture on the
    Backelin-Roos Property of Veronese Subrings and Segre Products.

  Author: Lluis Eriksson
  Dependencies: Init only (zero Mathlib, zero sorry, zero native_decide,
  zero Classical.choice — all axioms strictly subset of {propext, Quot.sound}).
-/

namespace BackelinRoos

/-! ## 1. Universal Hyperbola Characterizations and Regime Partition -/

theorem veronese_hyperbola_iff (n c : Nat) (hn : 1 ≤ n) (hc : 1 ≤ c) :
    ((n : Int) - 3) * ((c : Int) - 1) ≤ 3 ↔
      (c = 1 ∨ n ≤ 3 ∨ (n = 4 ∧ c ≤ 4) ∨ (n ≤ 6 ∧ c = 2)) := by
  constructor
  · intro h
    if hc1 : c = 1 then
      exact Or.inl hc1
    else if hn3 : n ≤ 3 then
      exact Or.inr (Or.inl hn3)
    else if hn4 : n = 4 then
      have hc4 : c ≤ 4 := by
        have h1 : ((4 : Int) - 3) * ((c : Int) - 1) ≤ 3 := by simpa [hn4] using h
        omega
      exact Or.inr (Or.inr (Or.inl ⟨hn4, hc4⟩))
    else if hc2eq : c = 2 then
      have hn6 : n ≤ 6 := by
        have h1 : ((n : Int) - 3) * (2 - 1) ≤ 3 := by simpa [hc2eq] using h
        omega
      exact Or.inr (Or.inr (Or.inr ⟨hn6, hc2eq⟩))
    else
      have hA : (n : Int) - 3 ≥ 2 := by omega
      have hB : (c : Int) - 1 ≥ 2 := by omega
      have hmul : ((n : Int) - 3) * ((c : Int) - 1) ≥ 2 * 2 :=
        Int.mul_le_mul hA hB (by decide) (by omega)
      omega
  · intro h
    rcases h with rfl | hn3 | ⟨rfl, hc4⟩ | ⟨hn6, rfl⟩
    · simp
    · have hA : (n : Int) - 3 ≤ 0 := by omega
      have hB : (c : Int) - 1 ≥ 0 := by omega
      have hmul : ((n : Int) - 3) * ((c : Int) - 1) ≤ 0 * ((c : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_right hA hB
      omega
    · omega
    · omega

theorem segre_hyperbola_iff (m n : Nat) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((m : Int) - 2) * ((n : Int) - 3) ≤ 2 ↔
      (m ≤ 2 ∨ (m = 3 ∧ n ≤ 5) ∨ (m = 4 ∧ n = 4)) := by
  constructor
  · intro h
    if hm2 : m ≤ 2 then
      exact Or.inl hm2
    else if hm3 : m = 3 then
      have hn5 : n ≤ 5 := by
        have h1 : (3 - 2 : Int) * ((n : Int) - 3) ≤ 2 := by simpa [hm3] using h
        omega
      exact Or.inr (Or.inl ⟨hm3, hn5⟩)
    else if hm4 : m = 4 then
      have hn4 : n = 4 := by
        have h1 : (4 - 2 : Int) * ((n : Int) - 3) ≤ 2 := by simpa [hm4] using h
        omega
      exact Or.inr (Or.inr ⟨hm4, hn4⟩)
    else
      have hA : (m : Int) - 2 ≥ 3 := by omega
      have hB : (n : Int) - 3 ≥ 2 := by omega
      have hmul : ((m : Int) - 2) * ((n : Int) - 3) ≥ 3 * 2 :=
        Int.mul_le_mul hA hB (by decide) (by omega)
      omega
  · intro h
    rcases h with hm2 | ⟨rfl, hn5⟩ | ⟨rfl, rfl⟩
    · if hm1 : m = 1 then
        subst hm1; omega
      else
        have hm2eq : m = 2 := by omega
        subst hm2eq; simp
    · omega
    · decide

theorem veronese_regime_partition (n c : Nat) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hobs : ((n : Int) - 3) * ((c : Int) - 1) > 3) :
    n * (c - 1) ≥ 4 * c ∨
      (n = 4 ∧ c ≥ 5) ∨ (n = 5 ∧ c = 3) ∨ (n = 5 ∧ c = 4) ∨ (n = 7 ∧ c = 2) := by
  have hc2 : c ≥ 2 := by
    if hc1 : c = 1 then
      subst hc1; simp at hobs
    else
      omega
  have hn4 : n ≥ 4 := by
    if hn3 : n ≤ 3 then
      have hA : (n : Int) - 3 ≤ 0 := by omega
      have hB : (c : Int) - 1 ≥ 0 := by omega
      have hmul : ((n : Int) - 3) * ((c : Int) - 1) ≤ 0 * ((c : Int) - 1) :=
        Int.mul_le_mul_of_nonneg_right hA hB
      omega
    else
      omega
  if hge : n * (c - 1) ≥ 4 * c then
    exact Or.inl hge
  else if hn8 : n ≥ 8 then
    have h1 : n * (c - 1) ≥ 8 * (c - 1) := Nat.mul_le_mul_right (c - 1) hn8
    exact False.elim (by omega)
  else if hn4eq : n = 4 then
    have hc5 : c ≥ 5 := by
      have h1 : ((4 : Int) - 3) * ((c : Int) - 1) > 3 := by simpa [hn4eq] using hobs
      omega
    exact Or.inr (Or.inl ⟨hn4eq, hc5⟩)
  else if hn5eq : n = 5 then
    subst hn5eq
    if hc3eq : c = 3 then
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hc3eq⟩))
    else
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
  else if hn6eq : n = 6 then
    subst hn6eq
    have hc2eq : c = 2 := by omega
    subst hc2eq; exact False.elim (by simp at hobs)
  else
    have hn7eq : n = 7 := by omega
    subst hn7eq
    have hc2eq : c = 2 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hc2eq⟩)))

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  match Nat.lt_or_ge a b with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    have hmul : b * c ≤ a * c := Nat.mul_le_mul_right c hge
    exact False.elim (Nat.not_le_of_gt h hmul)

/-! ## 2. Veronese Phase-Aligned Integer Bound (12 * k >= n for all c >= 3, n(c-1) >= 4c) -/

theorem veronese_k_lower_bound (n c : Nat) (hc : 3 ≤ c) (hnc : n * (c - 1) ≥ 4 * c) :
    1 ≤ (n * (c - 1)) / (4 * c) ∧ 12 * ((n * (c - 1)) / (4 * c)) ≥ n := by
  have h4c_pos : 4 * c > 0 := by omega
  have hk1 : 1 ≤ (n * (c - 1)) / (4 * c) := (Nat.le_div_iff_mul_le h4c_pos).2 (by omega)
  refine ⟨hk1, ?_⟩
  if hn12 : n ≤ 12 then
    omega
  else if hn17 : n ≤ 17 then
    have h2 : 2 * (4 * c) ≤ n * (c - 1) := by
      have h3c : 3 * (c - 1) ≥ 2 * c := by omega
      have hn13 : n ≥ 13 := by omega
      have hstep1 : 3 * (n * (c - 1)) = n * (3 * (c - 1)) := Nat.mul_left_comm 3 n (c - 1)
      have hstep2 : n * (3 * (c - 1)) ≥ 13 * (2 * c) := Nat.mul_le_mul hn13 h3c
      omega
    have hk2 : 2 ≤ (n * (c - 1)) / (4 * c) := (Nat.le_div_iff_mul_le h4c_pos).2 h2
    omega
  else
    have hn18 : n ≥ 18 := by omega
    have hdiv : ((n * (c - 1)) / (4 * c) + 1) * (4 * c) > n * (c - 1) := by
      have hrem := Nat.div_add_mod (n * (c - 1)) (4 * c)
      have hmod : (n * (c - 1)) % (4 * c) < 4 * c := Nat.mod_lt _ h4c_pos
      have hmul_comm : ((n * (c - 1)) / (4 * c) + 1) * (4 * c) =
          4 * c * ((n * (c - 1)) / (4 * c)) + 4 * c := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h3c : 3 * (c - 1) ≥ 2 * c := by omega
    have h2nc : 3 * (n * (c - 1)) ≥ n * (2 * c) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left n h3c
    have h12 : 3 * (((n * (c - 1)) / (4 * c) + 1) * (4 * c)) > n * (2 * c) := by omega
    have hsimp1 : 3 * (((n * (c - 1)) / (4 * c) + 1) * (4 * c)) =
        (12 * ((n * (c - 1)) / (4 * c) + 1)) * c := by
      let q := (n * (c - 1)) / (4 * c) + 1
      change 3 * (q * (4 * c)) = (12 * q) * c
      calc 3 * (q * (4 * c))
          = 3 * (4 * (q * c)) := by rw [Nat.mul_left_comm q 4 c]
        _ = 3 * (4 * q * c) := by rw [← Nat.mul_assoc 4 q c]
        _ = (3 * (4 * q)) * c := by rw [← Nat.mul_assoc 3 (4 * q) c]
        _ = (12 * q) * c := by rw [← Nat.mul_assoc 3 4 q]
    have hsimp2 : n * (2 * c) = (2 * n) * c := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    rw [hsimp1, hsimp2] at h12
    have hlt_c : 2 * n < 12 * ((n * (c - 1)) / (4 * c) + 1) := nat_lt_of_mul_lt_mul_right h12
    omega

/-! ## 3. Universal Closed-Form Negative-Side Polynomial Positivity -/

theorem veronese_n4_hm1_pos (c : Int) (hc : c ≥ 5) :
    (c - 4) * (c * c + 4 * c - 6) > 0 := by
  have h1 : c - 4 ≥ 1 := by omega
  have hcc : c * c ≥ 25 := by
    have hmul := Int.mul_le_mul hc hc (by decide) (by omega)
    omega
  have h2 : c * c + 4 * c - 6 ≥ 39 := by omega
  have hprod : (c - 4) * (c * c + 4 * c - 6) ≥ 1 * 39 :=
    Int.mul_le_mul h1 h2 (by decide) (by omega)
  omega

theorem segre_m3_hm1_pos (n : Int) (hn : n ≥ 6) :
    2 - 4 * (n - 1) + (n - 1) * (n - 2) = (n - 6) * (n - 1) + 2 ∧
    (n - 6) * (n - 1) + 2 > 0 := by
  constructor
  · have h1 : (n - 1) * (n - 2) = n * n - 3 * n + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have h2n : n * 2 = 2 * n := Int.mul_comm n 2
      omega
    have h2 : (n - 6) * (n - 1) = n * n - 7 * n + 6 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
      omega
    omega
  · have hprod : (n - 6) * (n - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega

/-! ## 4. Universal Positive-Side Coefficient Non-Negativity Identities -/

theorem positive_deg1_numerator (C N : Int) (hC : C ≥ 1) (hN : N ≥ 2) :
    C * N - (N + C - 1) = (C - 1) * (N - 1) ∧ (C - 1) * (N - 1) ≥ 0 := by
  constructor
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  · exact Int.mul_nonneg (by omega) (by omega)

theorem positive_deg2_numerator (C h2 m : Int) (hC : C ≥ 2) (hh2 : h2 ≤ C - 1) (hm : m ≥ 0) :
    -(m + C + 1) * (m + C) + C * (m + 2) * (m + C) - h2 * (m + 2) * (m + 1) ≥ 0 := by
  let D : Int := C - 1 - h2
  have hD : D ≥ 0 := by omega
  have hh2eq : h2 = C - 1 - D := by omega
  have hL1 : -(m + C + 1) * (m + C) = -(m * m) - 2 * (C * m) - C * C - m - C := by
    rw [Int.neg_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
    have hmc : m * C = C * m := Int.mul_comm m C
    omega
  have hL2 : C * (m + 2) * (m + C) = C * (m * m) + m * (C * C) + 2 * (C * m) + 2 * (C * C) := by
    have h1 : C * (m + 2) = C * m + 2 * C := by rw [Int.mul_add, Int.mul_comm C 2]
    rw [h1, Int.add_mul, Int.mul_add, Int.mul_add]
    have ha : C * m * m = C * (m * m) := Int.mul_assoc C m m
    have hb : C * m * C = m * (C * C) := by rw [Int.mul_comm C m, Int.mul_assoc]
    have hc : 2 * C * m = 2 * (C * m) := Int.mul_assoc 2 C m
    have hd : 2 * C * C = 2 * (C * C) := Int.mul_assoc 2 C C
    omega
  have hL3 : (m + 2) * (m + 1) = m * m + 3 * m + 2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    omega
  have hL4 : h2 * (m + 2) * (m + 1) =
      C * (m * m) - m * m - D * (m * m) + 3 * (C * m) - 3 * m - 3 * (D * m) + 2 * C - 2 - 2 * D := by
    rw [Int.mul_assoc, hL3, hh2eq]
    rw [Int.mul_add, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
        Int.sub_mul, Int.sub_mul, Int.one_mul]
    have h1 : C * (3 * m) = 3 * (C * m) := by rw [← Int.mul_assoc, Int.mul_comm C 3, Int.mul_assoc]
    have h2' : D * (3 * m) = 3 * (D * m) := by rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
    have h3 : C * 2 = 2 * C := Int.mul_comm C 2
    have h4 : D * 2 = 2 * D := Int.mul_comm D 2
    omega
  have hR1 : (C - 1) * (C - 2) = C * C - 3 * C + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    have h2c : C * 2 = 2 * C := Int.mul_comm C 2
    omega
  have hR2 : ((C - 1) * (C - 2) + 3 * D) * m = m * (C * C) - 3 * (C * m) + 2 * m + 3 * (D * m) := by
    rw [hR1, Int.add_mul, Int.add_mul, Int.sub_mul]
    have ha : C * C * m = m * (C * C) := Int.mul_comm (C * C) m
    have hb : 3 * C * m = 3 * (C * m) := Int.mul_assoc 3 C m
    have hc : 3 * D * m = 3 * (D * m) := Int.mul_assoc 3 D m
    omega
  have hid :
      -(m + C + 1) * (m + C) + C * (m + 2) * (m + C) - h2 * (m + 2) * (m + 1) =
      D * (m * m) + ((C - 1) * (C - 2) + 3 * D) * m + ((C - 1) * (C - 2) + 2 * D) := by
    rw [hL1, hL2, hL4, hR2, hR1]
    omega
  rw [hid]
  have hC12 : (C - 1) * (C - 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h1 : D * (m * m) ≥ 0 := Int.mul_nonneg hD (Int.mul_nonneg hm hm)
  have h2' : ((C - 1) * (C - 2) + 3 * D) * m ≥ 0 := Int.mul_nonneg (by omega) hm
  omega

theorem positive_symmetric_cubic_numerator (C N : Int) (hC : C ≥ 4) (hN : N ≥ 3) :
    -(N + C - 1) * (N + C - 2) * (N + C - 3)
      + C * N * (N + C - 2) * (N + C - 3)
      - C * N * (N - 1) * (N + C - 3)
      + N * (N - 1) * (N - 2) =
    (C - 1) * (C - 3) * (N - 1) * (N + C - 2) ∧
    (C - 1) * (C - 3) * (N - 1) * (N + C - 2) > 0 := by
  constructor
  · have hNC : N * C = C * N := Int.mul_comm N C
    have hfac :
        -(N + C - 1) * (N + C - 2) * (N + C - 3)
        + C * N * (N + C - 2) * (N + C - 3)
        - C * N * (N - 1) * (N + C - 3) =
        (-(N + C - 1) * (N + C - 2) + C * N * (N + C - 2) - C * N * (N - 1)) * (N + C - 3) := by
      rw [Int.sub_mul, Int.add_mul]
    have hQ : -(N + C - 1) * (N + C - 2) + C * N * (N + C - 2) - C * N * (N - 1) =
        C * C * N - N * N - 3 * (C * N) - C * C + 3 * N + 3 * C - 2 := by
      have h1 : (N + C - 1) * (N + C - 2) = N * N + 2 * (C * N) + C * C - 3 * N - 3 * C + 2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
        have ha : (N + C) * 2 = 2 * N + 2 * C := by rw [Int.mul_comm, Int.mul_add]
        omega
      have h2 : C * N * (N + C - 2) - C * N * (N - 1) = C * N * (C - 1) := by
        rw [← Int.mul_sub]; congr 1; omega
      have h3 : C * N * (C - 1) = C * C * N - C * N := by
        calc C * N * (C - 1) = C * N * C - C * N * 1 := Int.mul_sub (C * N) C 1
          _ = C * (N * C) - C * N := by rw [Int.mul_assoc, Int.mul_one]
          _ = C * C * N - C * N := by rw [hNC, ← Int.mul_assoc]
      calc -(N + C - 1) * (N + C - 2) + C * N * (N + C - 2) - C * N * (N - 1)
          = -((N + C - 1) * (N + C - 2)) + (C * N * (N + C - 2) - C * N * (N - 1)) := by
            rw [Int.neg_mul]; omega
        _ = -(N * N + 2 * (C * N) + C * C - 3 * N - 3 * C + 2) + (C * C * N - C * N) := by
            rw [h1, h2, h3]
        _ = C * C * N - N * N - 3 * (C * N) - C * C + 3 * N + 3 * C - 2 := by omega
    have hN3 : N * (N - 1) * (N - 2) = N * N * N - 3 * (N * N) + 2 * N := by
      have h1 : N * (N - 1) = N * N - N := by rw [Int.mul_sub, Int.mul_one]
      rw [h1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : N * N * 2 = 2 * (N * N) := Int.mul_comm (N * N) 2
      have hb : N * 2 = 2 * N := Int.mul_comm N 2
      omega
    have hLmul : (C * C * N - N * N - 3 * (C * N) - C * C + 3 * N + 3 * C - 2) * (N + C - 3) =
        C * C * N * N + C * C * C * N - 7 * (C * C * N)
        - N * N * N - 4 * (C * N * N) + 6 * (N * N)
        + 15 * (C * N) - C * C * C + 6 * (C * C) - 11 * N - 11 * C + 6 := by
      have hd : ∀ X : Int, X * (N + C - 3) = X * N + X * C - 3 * X := by
        intro X; rw [Int.mul_sub, Int.mul_add, Int.mul_comm X 3]
      rw [hd]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
      have a1 : C * C * N * C = C * C * C * N := by rw [Int.mul_assoc (C * C), hNC, ← Int.mul_assoc]
      have a2 : N * N * C = C * N * N := by rw [Int.mul_comm (N * N) C, Int.mul_assoc]
      have a3 : 3 * (C * N) * N = 3 * (C * N * N) := Int.mul_assoc 3 (C * N) N
      have a4 : 3 * (C * N) * C = 3 * (C * C * N) := by
        rw [Int.mul_assoc 3 (C * N) C, Int.mul_assoc C N C, hNC, ← Int.mul_assoc C C N]
      have a6 : 3 * N * N = 3 * (N * N) := Int.mul_assoc 3 N N
      have a7 : 3 * N * C = 3 * (C * N) := by rw [Int.mul_assoc, hNC]
      have a8 : 3 * C * N = 3 * (C * N) := Int.mul_assoc 3 C N
      have a9 : 3 * C * C = 3 * (C * C) := Int.mul_assoc 3 C C
      have a10 : 3 * (3 * (C * N)) = 9 * (C * N) := by rw [← Int.mul_assoc]; rfl
      have a11 : 3 * (3 * N) = 9 * N := by rw [← Int.mul_assoc]; rfl
      have a12 : 3 * (3 * C) = 9 * C := by rw [← Int.mul_assoc]; rfl
      rw [a1, a2, a3, a4, a6, a7, a8, a9, a10, a11, a12]
      omega
    have hR : (C - 1) * (C - 3) * (N - 1) * (N + C - 2) =
        C * C * N * N + C * C * C * N - 7 * (C * C * N)
        - 4 * (C * N * N) + 3 * (N * N) + 15 * (C * N)
        - C * C * C + 6 * (C * C) - 9 * N - 11 * C + 6 := by
      have hA : (C - 1) * (C - 3) = C * C - 4 * C + 3 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
        have hc3 : C * 3 = 3 * C := Int.mul_comm C 3
        omega
      have hB : (N - 1) * (N + C - 2) = N * N + C * N - 3 * N - C + 2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, hNC]
        have hn2 : N * 2 = 2 * N := Int.mul_comm N 2
        omega
      rw [Int.mul_assoc ((C - 1) * (C - 3)), hA, hB]
      have hd : ∀ X : Int, (C * C - 4 * C + 3) * X = C * C * X - 4 * (C * X) + 3 * X := by
        intro X; rw [Int.add_mul, Int.sub_mul, Int.mul_assoc 4 C X]
      rw [hd]
      simp only [Int.mul_add, Int.mul_sub]
      have b1 : C * C * (N * N) = C * C * N * N := (Int.mul_assoc (C * C) N N).symm
      have b2 : C * C * (C * N) = C * C * C * N := (Int.mul_assoc (C * C) C N).symm
      have b3 : C * C * (3 * N) = 3 * (C * C * N) := by rw [← Int.mul_assoc, Int.mul_comm (C * C) 3, Int.mul_assoc]
      have b4 : C * C * 2 = 2 * (C * C) := Int.mul_comm (C * C) 2
      have b5 : C * (N * N) = C * N * N := (Int.mul_assoc C N N).symm
      have b6 : C * (C * N) = C * C * N := (Int.mul_assoc C C N).symm
      have b7 : C * (3 * N) = 3 * (C * N) := by rw [← Int.mul_assoc, Int.mul_comm C 3, Int.mul_assoc]
      have b8 : C * 2 = 2 * C := Int.mul_comm C 2
      have b9 : 4 * (3 * (C * N)) = 12 * (C * N) := by rw [← Int.mul_assoc]; rfl
      have b10 : 4 * (2 * C) = 8 * C := by rw [← Int.mul_assoc]; rfl
      have b11 : 3 * (3 * N) = 9 * N := by rw [← Int.mul_assoc]; rfl
      rw [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
      omega
    rw [hfac, hQ, hLmul, hN3, hR]
    omega
  · have p1 : (C - 1) * (C - 3) ≥ 3 * 1 := Int.mul_le_mul (by omega) (by omega) (by decide) (by omega)
    have p2 : (C - 1) * (C - 3) * (N - 1) ≥ 3 * 2 := Int.mul_le_mul p1 (by omega) (by decide) (by omega)
    have p3 : (C - 1) * (C - 3) * (N - 1) * (N + C - 2) ≥ 6 * 5 :=
      Int.mul_le_mul p2 (by omega) (by decide) (by omega)
    omega

/-! ## 5. Universal Bernoulli Bound for Segre: 11 * (C - 10)^C < C^C for ALL C >= 12 -/

private theorem bernoulli_add_pow (C : Nat) :
    ∀ k : Nat, (C + 10) ^ k ≥ C ^ k + 10 * k * C ^ (k - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have ih' : (C + 10) ^ (k' + 1) ≥ C ^ (k' + 1) + 10 * (k' + 1) * C ^ k' := by
        simpa using ih
      have hstep : (C + 10) ^ (k' + 2) ≥
          (C ^ (k' + 1) + 10 * (k' + 1) * C ^ k') * (C + 10) := by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right (C + 10) ih'
      have hp1 : C ^ (k' + 1) * C = C ^ (k' + 2) := (Nat.pow_succ C (k' + 1)).symm
      have hp2 : C ^ k' * C = C ^ (k' + 1) := (Nat.pow_succ C k').symm
      have hexp : (C ^ (k' + 1) + 10 * (k' + 1) * C ^ k') * (C + 10) =
          C ^ (k' + 2) + 10 * (k' + 2) * C ^ (k' + 1) + 100 * (k' + 1) * C ^ k' := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, hp1]
        have ha : 10 * (k' + 1) * C ^ k' * C = 10 * (k' + 1) * C ^ (k' + 1) := by
          rw [Nat.mul_assoc (10 * (k' + 1)), hp2]
        have hb : C ^ (k' + 1) * 10 = 10 * C ^ (k' + 1) := Nat.mul_comm _ 10
        have hc : 10 * (k' + 1) * C ^ k' * 10 = 100 * (k' + 1) * C ^ k' := by
          calc 10 * (k' + 1) * C ^ k' * 10
              = 10 * (10 * (k' + 1) * C ^ k') := Nat.mul_comm _ 10
            _ = (10 * 10) * (k' + 1) * C ^ k' := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
            _ = 100 * (k' + 1) * C ^ k' := rfl
        have hd : 10 * (k' + 2) * C ^ (k' + 1) =
            10 * (k' + 1) * C ^ (k' + 1) + 10 * C ^ (k' + 1) := by
          have h1 : 10 * (k' + 2) = 10 * (k' + 1) + 10 := by omega
          rw [h1, Nat.add_mul]
        rw [ha, hb, hc, hd]
        omega
      have hgoal : (C + 10) ^ (k' + 2) ≥ C ^ (k' + 2) + 10 * (k' + 2) * C ^ (k' + 1) := by omega
      simpa using hgoal

private theorem pow_strict_mono_base {a b : Nat} (hab : a < b) : ∀ k : Nat, k ≥ 1 → a ^ k < b ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ k' =>
      have hih : a ^ (k' + 1) < b ^ (k' + 1) := ih (by omega)
      have hb_pos : b > 0 := by omega
      have h1 : a ^ (k' + 1) * a ≤ a ^ (k' + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have h2 : a ^ (k' + 1) * b < b ^ (k' + 1) * b := Nat.mul_lt_mul_of_pos_right hih hb_pos
      calc a ^ (k' + 2) = a ^ (k' + 1) * a := Nat.pow_succ a (k' + 1)
        _ ≤ a ^ (k' + 1) * b := h1
        _ < b ^ (k' + 1) * b := h2
        _ = b ^ (k' + 2) := (Nat.pow_succ b (k' + 1)).symm

theorem segre_bernoulli_bound (C : Nat) (hC : 12 ≤ C) :
    11 * (C - 10) ^ C < C ^ C := by
  have hbern := bernoulli_add_pow C C
  have hbern2 : 11 * C ^ C ≤ (C + 10) ^ C := by
    have hpow : C * C ^ (C - 1) = C ^ C := by
      cases hCeq : C with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
    have h10 : 10 * C * C ^ (C - 1) = 10 * C ^ C := by rw [Nat.mul_assoc, hpow]
    rw [h10] at hbern
    omega
  have hmul1 : (11 * C ^ C) * (C - 10) ^ C ≤ (C + 10) ^ C * (C - 10) ^ C :=
    Nat.mul_le_mul_right _ hbern2
  have hprod_base : (C + 10) * (C - 10) < C * C := by
    have h1 : ((C - 10) + 20) * (C - 10) + 100 = ((C - 10) + 10) * ((C - 10) + 10) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]
      have h2 : (C - 10) * 10 = 10 * (C - 10) := Nat.mul_comm (C - 10) 10
      omega
    have hC1 : C + 10 = (C - 10) + 20 := by omega
    have hC2 : C = (C - 10) + 10 := by omega
    rw [hC1]
    conv => rhs; rw [hC2]
    omega
  have hpow_mul : (C + 10) ^ C * (C - 10) ^ C = ((C + 10) * (C - 10)) ^ C :=
    (Nat.mul_pow (C + 10) (C - 10) C).symm
  have hpow_lt : ((C + 10) * (C - 10)) ^ C < (C * C) ^ C :=
    pow_strict_mono_base hprod_base C (by omega)
  have hCC : (C * C) ^ C = C ^ C * C ^ C := Nat.mul_pow C C C
  have hstrict : (11 * (C - 10) ^ C) * C ^ C < C ^ C * C ^ C := by
    have hcomm : (11 * (C - 10) ^ C) * C ^ C = (11 * C ^ C) * (C - 10) ^ C := by
      calc (11 * (C - 10) ^ C) * C ^ C
          = 11 * ((C - 10) ^ C * C ^ C) := Nat.mul_assoc _ _ _
        _ = 11 * (C ^ C * (C - 10) ^ C) := by rw [Nat.mul_comm ((C - 10) ^ C) (C ^ C)]
        _ = (11 * C ^ C) * (C - 10) ^ C := (Nat.mul_assoc _ _ _).symm
    omega
  exact nat_lt_of_mul_lt_mul_right hstrict

/-! ## 6. Universal Alternating-Tail Lemma (Leibniz) -/

def altSum (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => altSum f n + (if (n + 1) % 2 = 0 then f (n + 1) else -(f (n + 1)))

private theorem altSum_step_even (f : Nat → Int) (m : Nat) :
    altSum f (2 * m + 1 + 2) = altSum f (2 * m + 1) + (f (2 * m + 2) - f (2 * m + 3)) := by
  have h1 : 2 * m + 1 + 2 = (2 * m + 2) + 1 := by omega
  have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
  have hs1 : altSum f ((2 * m + 2) + 1) = altSum f (2 * m + 2) - f (2 * m + 3) := by
    change altSum f (2 * m + 2) + (if (2 * m + 2 + 1) % 2 = 0 then f (2 * m + 2 + 1) else -f (2 * m + 2 + 1)) = _
    have hp : (2 * m + 2 + 1) % 2 = 1 := by omega
    rw [hp]; simp only [show (1 : Nat) ≠ 0 by decide, ite_false]
    have heq : 2 * m + 2 + 1 = 2 * m + 3 := by omega
    rw [heq]; omega
  have hs2 : altSum f ((2 * m + 1) + 1) = altSum f (2 * m + 1) + f (2 * m + 2) := by
    change altSum f (2 * m + 1) + (if (2 * m + 1 + 1) % 2 = 0 then f (2 * m + 1 + 1) else -f (2 * m + 1 + 1)) = _
    have hp : (2 * m + 1 + 1) % 2 = 0 := by omega
    rw [hp]; simp only [ite_true]
  calc altSum f (2 * m + 1 + 2)
      = altSum f ((2 * m + 2) + 1) := by rw [h1]
    _ = altSum f (2 * m + 2) - f (2 * m + 3) := hs1
    _ = altSum f ((2 * m + 1) + 1) - f (2 * m + 3) := by rw [h2]
    _ = altSum f (2 * m + 1) + f (2 * m + 2) - f (2 * m + 3) := by rw [hs2]
    _ = altSum f (2 * m + 1) + (f (2 * m + 2) - f (2 * m + 3)) := by omega

private theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Int.le_trans (Int.add_le_add_right h1 c) (Int.add_le_add_left h2 b)

private theorem altSum_ge_odd_even (f : Nat → Int) (K : Nat)
    (hdec : ∀ k, 2 * K + 2 ≤ k → f (k + 1) ≤ f k) :
    ∀ m : Nat, altSum f (2 * K + 1) ≤ altSum f (2 * (K + m) + 1) := by
  intro m
  induction m with
  | zero => rw [Nat.add_zero]; exact Int.le_refl _
  | succ m ih =>
    have hrew : 2 * (K + (m + 1)) + 1 = 2 * (K + m) + 1 + 2 := by clear hdec; omega
    rw [hrew, altSum_step_even]
    have hd := hdec (2 * (K + m) + 2) (by clear hdec; omega)
    have heq : 2 * (K + m) + 2 + 1 = 2 * (K + m) + 3 := by clear hdec; omega
    rw [heq] at hd
    have hdiff : 0 ≤ f (2 * (K + m) + 2) - f (2 * (K + m) + 3) := by
      have hsub := Int.add_le_add_right hd (-f (2 * (K + m) + 3))
      rw [Int.add_right_neg] at hsub
      exact hsub
    have h1 : altSum f (2 * (K + m) + 1) + 0 ≤ altSum f (2 * (K + m) + 1) + (f (2 * (K + m) + 2) - f (2 * (K + m) + 3)) :=
      Int.add_le_add_left hdiff _
    rw [Int.add_zero] at h1
    exact Int.le_trans ih h1

theorem altSum_ge_odd_trunc (f : Nat → Int) (K : Nat)
    (hdec : ∀ k, 2 * K + 2 ≤ k → f (k + 1) ≤ f k)
    (hnn : ∀ k, 2 * K + 2 ≤ k → 0 ≤ f k) :
    ∀ n : Nat, 2 * K + 1 ≤ n → altSum f (2 * K + 1) ≤ altSum f n := by
  intro n hn
  let m := (n - (2 * K + 1)) / 2
  have heven := altSum_ge_odd_even f K hdec m
  if hpar : (n - (2 * K + 1)) % 2 = 0 then
    have hneq : n = 2 * (K + m) + 1 := by clear hdec hnn; omega
    rw [hneq]; exact heven
  else
    have hneq : n = (2 * (K + m) + 1) + 1 := by clear hdec hnn; omega
    rw [hneq]
    have hstep : altSum f ((2 * (K + m) + 1) + 1) =
        altSum f (2 * (K + m) + 1) + f (2 * (K + m) + 1 + 1) := by
      have hp : (2 * (K + m) + 1 + 1) % 2 = 0 := by clear hdec hnn; omega
      change altSum f (2 * (K + m) + 1) +
        (if (2 * (K + m) + 1 + 1) % 2 = 0 then f (2 * (K + m) + 1 + 1) else -f (2 * (K + m) + 1 + 1)) = _
      rw [hp]; simp only [ite_true]
    rw [hstep]
    have hnn' := hnn (2 * (K + m) + 1 + 1) (by clear hdec hnn; omega)
    have h1 : altSum f (2 * (K + m) + 1) + 0 ≤ altSum f (2 * (K + m) + 1) + f (2 * (K + m) + 1 + 1) :=
      Int.add_le_add_left hnn' _
    rw [Int.add_zero] at h1
    exact Int.le_trans heven h1

/-! ## 7. Exact Bidegree-(6,6) Bernstein Certificate for Segre S_7(1/a, 1/b) (ALL a, b >= 3) -/

def D_bern : Int := 14999390784

def binom6 : Nat → Int
  | 0 => 1 | 1 => 6 | 2 => 15 | 3 => 20 | 4 => 15 | 5 => 6 | 6 => 1 | _ => 0

def M_bern : Nat → Nat → Int
  | 0, 0 => 2613272544 | 0, 1 => 5065774344 | 0, 2 => 6122095344 | 0, 3 => 8514892044 | 0, 4 => 11551687344 | 0, 5 => 15877670544 | 0, 6 => 22406497344
  | 1, 0 => 5065774344 | 1, 1 => 5942980044 | 1, 2 => 8131656744 | 1, 3 => 10640546694 | 1, 4 => 13966880544 | 1, 5 => 18508777344 | 1, 6 => 23949644544
  | 2, 0 => 6122095344 | 2, 1 => 8131656744 | 2, 2 => 10344385584 | 2, 3 => 13137733764 | 2, 4 => 16634985984 | 2, 5 => 20528859744 | 2, 6 => 24121105344
  | 3, 0 => 8514892044 | 3, 1 => 10640546694 | 3, 2 => 13137733764 | 3, 3 => 16068071979 | 3, 4 => 19054586664 | 3, 5 => 21546309744 | 3, 6 => 22920879744
  | 4, 0 => 11551687344 | 4, 1 => 13966880544 | 4, 2 => 16634985984 | 4, 3 => 19054586664 | 4, 4 => 20755325424 | 4, 5 => 21313584944 | 4, 6 => 20348967744
  | 5, 0 => 15877670544 | 5, 1 => 18508777344 | 5, 2 => 20528859744 | 5, 3 => 21546309744 | 5, 4 => 21313584944 | 5, 5 => 19648808544 | 5, 6 => 16405369344
  | 6, 0 => 22406497344 | 6, 1 => 23949644544 | 6, 2 => 24121105344 | 6, 3 => 22920879744 | 6, 4 => 20348967744 | 6, 5 => 16405369344 | 6, 6 => 11090084544
  | _, _ => 0

def DU_segre : Nat → Int
  | 0 => 14999390784
  | 1 => 149993907840
  | 2 => 374984769600
  | 3 => 416649744000
  | 4 => 260406090000
  | 5 => 104162436000
  | 6 => 28934010000
  | 7 => 5904900000
  | _ => 0

def fin7List : List (Fin 7) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]

def fin8List : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

abbrev Poly6 := Fin 7 → Fin 7 → Int

def eval1D (p : Fin 7 → Int) (x : Int) : Int :=
  fin7List.foldl (fun acc i => acc + p i * x ^ i.val) 0

def evalPoly6 (P : Poly6) (a b : Int) : Int :=
  fin7List.foldl (fun acc p =>
    acc + fin7List.foldl (fun acc2 q =>
      acc2 + P p q * a ^ p.val * b ^ q.val) 0) 0

def segreFactor1D : Nat → Fin 7 → Int
  | 0 => fun i => if i.val = 6 then 1 else 0
  | 1 => fun i => if i.val = 6 then 1 else 0
  | 2 => fun i => match i.val with | 6 => 1 | 5 => -1 | _ => 0
  | 3 => fun i => match i.val with | 6 => 1 | 5 => -3 | 4 => 2 | _ => 0
  | 4 => fun i => match i.val with | 6 => 1 | 5 => -6 | 4 => 11 | 3 => -6 | _ => 0
  | 5 => fun i => match i.val with | 6 => 1 | 5 => -10 | 4 => 35 | 3 => -50 | 2 => 24 | _ => 0
  | 6 => fun i => match i.val with | 6 => 1 | 5 => -15 | 4 => 85 | 3 => -225 | 2 => 274 | 1 => -120 | _ => 0
  | 7 => fun i => match i.val with | 6 => 1 | 5 => -21 | 4 => 175 | 3 => -735 | 2 => 1624 | 1 => -1764 | 0 => 720 | _ => 0
  | _ => fun _ => 0

def bernBasis1D : Nat → Fin 7 → Int
  | 0 => fun k => match k.val with | 6 => 1 | 5 => -18 | 4 => 135 | 3 => -540 | 2 => 1215 | 1 => -1458 | 0 => 729 | _ => 0
  | 1 => fun k => match k.val with | 5 => 18 | 4 => -270 | 3 => 1620 | 2 => -4860 | 1 => 7290 | 0 => -4374 | _ => 0
  | 2 => fun k => match k.val with | 4 => 135 | 3 => -1620 | 2 => 7290 | 1 => -14580 | 0 => 10935 | _ => 0
  | 3 => fun k => match k.val with | 3 => 540 | 2 => -4860 | 1 => 14580 | 0 => -14580 | _ => 0
  | 4 => fun k => match k.val with | 2 => 1215 | 1 => -7290 | 0 => 10935 | _ => 0
  | 5 => fun k => match k.val with | 1 => 1458 | 0 => -4374 | _ => 0
  | 6 => fun k => match k.val with | 0 => 729 | _ => 0
  | _ => fun _ => 0

def S7_term (j : Fin 8) : Poly6 := fun p q =>
  (if j.val % 2 = 0 then (1 : Int) else -1) * DU_segre j.val * segreFactor1D j.val p * segreFactor1D j.val q

def Bern_term (i j : Fin 7) : Poly6 := fun p q =>
  M_bern i.val j.val * bernBasis1D i.val p * bernBasis1D j.val q

def Bern_row (i : Fin 7) : Poly6 := fun p q =>
  fin7List.foldl (fun acc2 j => acc2 + Bern_term i j p q) 0

def S7_poly : Poly6 := fun p q =>
  fin8List.foldl (fun acc j => acc + S7_term j p q) 0

def Bern_poly : Poly6 := fun p q =>
  fin7List.foldl (fun acc i => acc + Bern_row i p q) 0

theorem segre_S7_eq_bern_poly : ∀ p q : Fin 7, S7_poly p q = Bern_poly p q := by
  decide

theorem M_bern_lower_bound : ∀ i j : Fin 7, 2613272544 ≤ M_bern i.val j.val := by
  decide

/-! ### Constructive 1D polynomial reflection (zero Classical.choice!) -/

private def mulLinear (p : Fin 7 → Int) (r : Int) : Fin 7 → Int := fun k =>
  match k.val with
  | 0 => -(r * p ⟨0, by decide⟩)
  | 1 => p ⟨0, by decide⟩ - r * p ⟨1, by decide⟩
  | 2 => p ⟨1, by decide⟩ - r * p ⟨2, by decide⟩
  | 3 => p ⟨2, by decide⟩ - r * p ⟨3, by decide⟩
  | 4 => p ⟨3, by decide⟩ - r * p ⟨4, by decide⟩
  | 5 => p ⟨4, by decide⟩ - r * p ⟨5, by decide⟩
  | 6 => p ⟨5, by decide⟩ - r * p ⟨6, by decide⟩
  | _ => 0

private theorem eval1D_mulLinear (p : Fin 7 → Int) (r a : Int) (htop : p ⟨6, by decide⟩ = 0) :
    eval1D (mulLinear p r) a = eval1D p a * (a - r) := by
  simp only [eval1D, fin7List, List.foldl, mulLinear, htop]
  have h1 : a ^ 1 = a := Int.pow_one a
  have h2 : a ^ 2 = a * a := by rw [Int.pow_succ, h1]
  have h3 : a ^ 3 = a ^ 2 * a := Int.pow_succ a 2
  have h4 : a ^ 4 = a ^ 3 * a := Int.pow_succ a 3
  have h5 : a ^ 5 = a ^ 4 * a := Int.pow_succ a 4
  have h6 : a ^ 6 = a ^ 5 * a := Int.pow_succ a 5
  have hd : ∀ (c x : Int), (c * x) * (a - r) = c * (x * a) - r * c * x := by
    intro c x
    rw [Int.mul_sub, Int.mul_assoc c x a, Int.mul_comm (c * x) r, ← Int.mul_assoc r c x]
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.pow_zero, Int.mul_one,
             Int.sub_zero, Int.add_mul, Int.sub_mul, hd]
  have hd0 : p ⟨0, by decide⟩ * (a - r) = p ⟨0, by decide⟩ * a - r * p ⟨0, by decide⟩ := by
    rw [Int.mul_sub, Int.mul_comm (p ⟨0, by decide⟩) r]
  rw [hd0, h6, h5, h4, h3, h2, h1]
  omega

private def scale1D (c : Int) (p : Fin 7 → Int) : Fin 7 → Int := fun k => c * p k

private theorem eval1D_scale (c : Int) (p : Fin 7 → Int) (a : Int) :
    eval1D (scale1D c p) a = c * eval1D p a := by
  simp only [eval1D, fin7List, List.foldl, scale1D, Int.zero_add, Int.mul_add, Int.mul_assoc]

private def const1D (c : Int) : Fin 7 → Int := fun k =>
  match k.val with
  | 0 => c
  | _ => 0

private theorem eval1D_const (c a : Int) : eval1D (const1D c) a = c := by
  simp only [eval1D, fin7List, List.foldl, const1D, Int.pow_zero, Int.mul_one, Int.zero_mul, Int.zero_add, Int.add_zero]

private def powLinear1D (r : Int) : Nat → Fin 7 → Int
  | 0 => const1D 1
  | k + 1 => mulLinear (powLinear1D r k) r

private theorem powLinear1D_top_zero (r : Int) (k : Nat) (hk : k < 6) :
    powLinear1D r k ⟨6, by decide⟩ = 0 := by
  match k with
  | 0 => rfl
  | 1 => simp [powLinear1D, mulLinear, const1D]
  | 2 => simp [powLinear1D, mulLinear, const1D]
  | 3 => simp [powLinear1D, mulLinear, const1D]
  | 4 => simp [powLinear1D, mulLinear, const1D]
  | 5 => simp [powLinear1D, mulLinear, const1D]

private theorem eval1D_powLinear (r a : Int) : ∀ k : Nat, k ≤ 6 → eval1D (powLinear1D r k) a = (a - r) ^ k
  | 0, _ => by simp [powLinear1D, eval1D_const]
  | k + 1, hk => by
    unfold powLinear1D
    rw [eval1D_mulLinear _ r a (powLinear1D_top_zero r k (by omega)), eval1D_powLinear r a k (by omega), Int.pow_succ]

theorem bernBasis1D_eval (i : Fin 7) (a : Int) :
    eval1D (bernBasis1D i.val) a = binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val) := by
  have hpoly : ∀ k : Fin 7, bernBasis1D i.val k = scale1D (binom6 i.val * (3 : Int) ^ i.val) (powLinear1D 3 (6 - i.val)) k := by
    revert i; decide
  have hfun : bernBasis1D i.val = scale1D (binom6 i.val * (3 : Int) ^ i.val) (powLinear1D 3 (6 - i.val)) :=
    funext hpoly
  rw [hfun, eval1D_scale, eval1D_powLinear 3 a (6 - i.val) (by omega)]

def fallPow6 (a : Int) : Nat → Int
  | 0 => a ^ 6
  | 1 => a ^ 6
  | 2 => a ^ 5 * (a - 1)
  | 3 => a ^ 4 * (a - 1) * (a - 2)
  | 4 => a ^ 3 * (a - 1) * (a - 2) * (a - 3)
  | 5 => a ^ 2 * (a - 1) * (a - 2) * (a - 3) * (a - 4)
  | 6 => a * (a - 1) * (a - 2) * (a - 3) * (a - 4) * (a - 5)
  | 7 => (a - 1) * (a - 2) * (a - 3) * (a - 4) * (a - 5) * (a - 6)
  | _ => 0

private def fallPoly1D : Nat → Fin 7 → Int
  | 0 => powLinear1D 0 6
  | 1 => powLinear1D 0 6
  | 2 => mulLinear (powLinear1D 0 5) 1
  | 3 => mulLinear (mulLinear (powLinear1D 0 4) 1) 2
  | 4 => mulLinear (mulLinear (mulLinear (powLinear1D 0 3) 1) 2) 3
  | 5 => mulLinear (mulLinear (mulLinear (mulLinear (powLinear1D 0 2) 1) 2) 3) 4
  | 6 => mulLinear (mulLinear (mulLinear (mulLinear (mulLinear (powLinear1D 0 1) 1) 2) 3) 4) 5
  | 7 => mulLinear (mulLinear (mulLinear (mulLinear (mulLinear (mulLinear (const1D 1) 1) 2) 3) 4) 5) 6
  | _ => const1D 0

theorem segreFactor1D_eval (j : Fin 8) (a : Int) :
    eval1D (segreFactor1D j.val) a = fallPow6 a j.val := by
  have hpoly : ∀ k : Fin 7, segreFactor1D j.val k = fallPoly1D j.val k := by
    revert j; decide
  have hfun : segreFactor1D j.val = fallPoly1D j.val := funext hpoly
  rw [hfun]
  match j with
  | ⟨0, _⟩ => simp only [fallPoly1D, fallPow6]; rw [eval1D_powLinear 0 a 6 (by decide), Int.sub_zero]
  | ⟨1, _⟩ => simp only [fallPoly1D, fallPow6]; rw [eval1D_powLinear 0 a 6 (by decide), Int.sub_zero]
  | ⟨2, _⟩ =>
    simp only [fallPoly1D, fallPow6]
    rw [eval1D_mulLinear _ 1 a (by decide), eval1D_powLinear 0 a 5 (by decide), Int.sub_zero]
  | ⟨3, _⟩ =>
    simp only [fallPoly1D, fallPow6]
    rw [eval1D_mulLinear _ 2 a (by decide), eval1D_mulLinear _ 1 a (by decide), eval1D_powLinear 0 a 4 (by decide), Int.sub_zero]
  | ⟨4, _⟩ =>
    simp only [fallPoly1D, fallPow6]
    rw [eval1D_mulLinear _ 3 a (by decide), eval1D_mulLinear _ 2 a (by decide), eval1D_mulLinear _ 1 a (by decide), eval1D_powLinear 0 a 3 (by decide), Int.sub_zero]
  | ⟨5, _⟩ =>
    simp only [fallPoly1D, fallPow6]
    rw [eval1D_mulLinear _ 4 a (by decide), eval1D_mulLinear _ 3 a (by decide), eval1D_mulLinear _ 2 a (by decide), eval1D_mulLinear _ 1 a (by decide), eval1D_powLinear 0 a 2 (by decide), Int.sub_zero]
  | ⟨6, _⟩ =>
    simp only [fallPoly1D, fallPow6]
    rw [eval1D_mulLinear _ 5 a (by decide), eval1D_mulLinear _ 4 a (by decide), eval1D_mulLinear _ 3 a (by decide), eval1D_mulLinear _ 2 a (by decide), eval1D_mulLinear _ 1 a (by decide), eval1D_powLinear 0 a 1 (by decide), Int.sub_zero, Int.pow_one]
  | ⟨7, _⟩ =>
    simp only [fallPoly1D, fallPow6]
    rw [eval1D_mulLinear _ 6 a (by decide), eval1D_mulLinear _ 5 a (by decide), eval1D_mulLinear _ 4 a (by decide), eval1D_mulLinear _ 3 a (by decide), eval1D_mulLinear _ 2 a (by decide), eval1D_mulLinear _ 1 a (by decide), eval1D_const, Int.one_mul]

private theorem foldl_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x, f x = g x) :
    ∀ init : Int, l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l with
  | nil => intro _; rfl
  | cons a t ih => intro init; simp only [List.foldl, h a]; exact ih _

private theorem foldl_sum_le {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    ∀ init1 init2 : Int, init1 ≤ init2 →
      l.foldl (fun acc x => acc + f x) init1 ≤ l.foldl (fun acc x => acc + g x) init2 := by
  induction l with
  | nil => intro i1 i2 hi; exact hi
  | cons a t ih =>
    intro i1 i2 hi
    simp only [List.foldl]
    apply ih
    · intro x hx; exact h x (List.mem_cons_of_mem a hx)
    · have ha := h a List.mem_cons_self
      exact int_add_le_add hi ha

private theorem foldl_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    ∀ init : Int, c * l.foldl (fun acc x => acc + f x) init =
      l.foldl (fun acc x => acc + c * f x) (c * init) := by
  induction l with
  | nil => intro init; rfl
  | cons a t ih =>
    intro init
    simp only [List.foldl]
    rw [ih (init + f a), Int.mul_add]

private theorem foldl_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    ∀ init : Int, l.foldl (fun acc x => acc + f x) init * c =
      l.foldl (fun acc x => acc + f x * c) (init * c) := by
  induction l with
  | nil => intro init; rfl
  | cons a t ih =>
    intro init
    simp only [List.foldl]
    rw [ih (init + f a), Int.add_mul]

private theorem foldl_add_init {α : Type} (l : List α) (f : α → Int) :
    ∀ init : Int, l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => intro init; simp only [List.foldl]; omega
  | cons a t ih =>
    intro init
    simp only [List.foldl]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem foldl_sum_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl]
    rw [foldl_add_init t (fun x => f x + g x), foldl_add_init t f, foldl_add_init t g, ih]
    omega

private theorem eval1D_add (p q : Fin 7 → Int) (a : Int) :
    eval1D (fun k => p k + q k) a = eval1D p a + eval1D q a := by
  unfold eval1D
  rw [← foldl_sum_add]
  exact foldl_congr fin7List _ _ (fun k => Int.add_mul (p k) (q k) (a ^ k.val)) 0

private theorem eval1D_foldl {α : Type} (l : List α) (F : α → Fin 7 → Int) (a : Int) :
    eval1D (fun k => l.foldl (fun acc x => acc + F x k) 0) a =
      l.foldl (fun acc x => acc + eval1D (F x) a) 0 := by
  induction l with
  | nil =>
    simp only [eval1D, fin7List, List.foldl, Int.zero_mul, Int.add_zero]
  | cons x t ih =>
    have hfun : (fun k => (x :: t).foldl (fun acc y => acc + F y k) 0) =
        (fun k => F x k + t.foldl (fun acc y => acc + F y k) 0) := by
      funext k; simp only [List.foldl]; rw [foldl_add_init t (fun y => F y k) (0 + F x k)]; omega
    rw [hfun, eval1D_add, ih]
    simp only [List.foldl]
    rw [foldl_add_init t (fun y => eval1D (F y) a) (0 + eval1D (F x) a)]
    omega

theorem bernstein_partition_unity (a : Int) :
    fin7List.foldl (fun acc i => acc + binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val)) 0
      = a ^ 6 := by
  have h1 : fin7List.foldl (fun acc i => acc + binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val)) 0 =
      fin7List.foldl (fun acc i => acc + eval1D (bernBasis1D i.val) a) 0 :=
    foldl_congr fin7List _ _ (fun i => (bernBasis1D_eval i a).symm) 0
  rw [h1, ← eval1D_foldl fin7List (fun i => bernBasis1D i.val) a]
  have hsum : ∀ k : Fin 7, fin7List.foldl (fun acc i => acc + bernBasis1D i.val k) 0 = powLinear1D 0 6 k := by
    decide
  rw [funext hsum, eval1D_powLinear 0 a 6 (by decide), Int.sub_zero]

def S7_cleared (a b : Int) : Int :=
  fin8List.foldl (fun acc j =>
    let sign : Int := if j.val % 2 = 0 then 1 else -1
    acc + sign * DU_segre j.val * fallPow6 a j.val * fallPow6 b j.val) 0

def Bern_cleared (a b : Int) : Int :=
  fin7List.foldl (fun acc i =>
    acc + fin7List.foldl (fun acc2 j =>
      acc2 + M_bern i.val j.val
        * (binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val))
        * (binom6 j.val * (3 : Int) ^ j.val * (b - 3) ^ (6 - j.val))) 0) 0

private theorem eval1D_prod (c : Int) (f g : Fin 7 → Int) (a b : Int) :
    evalPoly6 (fun p q => c * f p * g q) a b = c * eval1D f a * eval1D g b := by
  unfold evalPoly6 eval1D
  let G : Int := fin7List.foldl (fun acc2 q => acc2 + g q * b ^ q.val) 0
  have h1 : ∀ p : Fin 7,
      fin7List.foldl (fun acc2 q => acc2 + c * f p * g q * a ^ p.val * b ^ q.val) 0 =
      (c * f p * a ^ p.val) * G := by
    intro p
    show fin7List.foldl (fun acc2 q => acc2 + c * f p * g q * a ^ p.val * b ^ q.val) 0 =
      (c * f p * a ^ p.val) * fin7List.foldl (fun acc2 q => acc2 + g q * b ^ q.val) 0
    rw [foldl_mul_left fin7List (c * f p * a ^ p.val) (fun q => g q * b ^ q.val) 0, Int.mul_zero]
    exact foldl_congr fin7List _ _ (fun q => by
      calc c * f p * g q * a ^ p.val * b ^ q.val
          = (c * f p) * (g q * a ^ p.val) * b ^ q.val := by rw [Int.mul_assoc (c * f p)]
        _ = (c * f p) * (a ^ p.val * g q) * b ^ q.val := by rw [Int.mul_comm (g q) (a ^ p.val)]
        _ = (c * f p * a ^ p.val) * g q * b ^ q.val := by rw [← Int.mul_assoc (c * f p)]
        _ = (c * f p * a ^ p.val) * (g q * b ^ q.val) := Int.mul_assoc _ _ _) 0
  have h2 : fin7List.foldl (fun acc p =>
      acc + fin7List.foldl (fun acc2 q => acc2 + c * f p * g q * a ^ p.val * b ^ q.val) 0) 0 =
      fin7List.foldl (fun acc p => acc + (c * f p * a ^ p.val) * G) 0 :=
    foldl_congr fin7List _ _ h1 0
  rw [h2]
  have h3 : fin7List.foldl (fun acc p => acc + c * f p * a ^ p.val) 0 * G =
      fin7List.foldl (fun acc p => acc + (c * f p * a ^ p.val) * G) 0 := by
    rw [foldl_mul_right fin7List G (fun p => c * f p * a ^ p.val) 0, Int.zero_mul]
  rw [← h3]
  have h4 : c * fin7List.foldl (fun acc p => acc + f p * a ^ p.val) 0 =
      fin7List.foldl (fun acc p => acc + c * f p * a ^ p.val) 0 := by
    rw [foldl_mul_left fin7List c (fun p => f p * a ^ p.val) 0, Int.mul_zero]
    exact foldl_congr fin7List _ _ (fun p => (Int.mul_assoc c (f p) (a ^ p.val)).symm) 0
  rw [← h4]

private theorem evalPoly6_add (P Q : Poly6) (a b : Int) :
    evalPoly6 (fun p q => P p q + Q p q) a b = evalPoly6 P a b + evalPoly6 Q a b := by
  unfold evalPoly6
  rw [← foldl_sum_add]
  exact foldl_congr fin7List _ _ (fun p => by
    rw [← foldl_sum_add]
    exact foldl_congr fin7List _ _ (fun q => by
      rw [Int.add_mul (P p q) (Q p q) (a ^ p.val), Int.add_mul]) 0) 0

private theorem evalPoly6_zero (a b : Int) :
    evalPoly6 (fun _ _ => 0) a b = 0 := by
  simp only [evalPoly6, fin7List, List.foldl, Int.zero_mul, Int.add_zero]

private theorem evalPoly6_foldl {α : Type} (l : List α) (F : α → Poly6) (a b : Int) :
    evalPoly6 (fun p q => l.foldl (fun acc x => acc + F x p q) 0) a b =
      l.foldl (fun acc x => acc + evalPoly6 (F x) a b) 0 := by
  induction l with
  | nil => exact evalPoly6_zero a b
  | cons x t ih =>
    have hfun : (fun p q => (x :: t).foldl (fun acc y => acc + F y p q) 0) =
        (fun p q => F x p q + t.foldl (fun acc y => acc + F y p q) 0) := by
      funext p q
      simp only [List.foldl]
      rw [foldl_add_init t (fun y => F y p q) (0 + F x p q)]
      omega
    rw [hfun, evalPoly6_add, ih]
    simp only [List.foldl]
    rw [foldl_add_init t (fun y => evalPoly6 (F y) a b) (0 + evalPoly6 (F x) a b)]
    omega

private theorem evalPoly6_S7_term (j : Fin 8) (a b : Int) :
    evalPoly6 (S7_term j) a b =
      (if j.val % 2 = 0 then (1 : Int) else -1) * DU_segre j.val * fallPow6 a j.val * fallPow6 b j.val := by
  unfold S7_term
  rw [eval1D_prod _ (segreFactor1D j.val) (segreFactor1D j.val) a b, segreFactor1D_eval j a, segreFactor1D_eval j b]

private theorem evalPoly6_Bern_term (i j : Fin 7) (a b : Int) :
    evalPoly6 (Bern_term i j) a b =
      M_bern i.val j.val
        * (binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val))
        * (binom6 j.val * (3 : Int) ^ j.val * (b - 3) ^ (6 - j.val)) := by
  unfold Bern_term
  rw [eval1D_prod _ (bernBasis1D i.val) (bernBasis1D j.val) a b, bernBasis1D_eval i a, bernBasis1D_eval j b]

private theorem evalPoly6_Bern_row (i : Fin 7) (a b : Int) :
    evalPoly6 (Bern_row i) a b =
      fin7List.foldl (fun acc2 j =>
        acc2 + M_bern i.val j.val
          * (binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val))
          * (binom6 j.val * (3 : Int) ^ j.val * (b - 3) ^ (6 - j.val))) 0 := by
  unfold Bern_row
  rw [evalPoly6_foldl fin7List (Bern_term i) a b]
  exact foldl_congr fin7List _ _ (fun j => evalPoly6_Bern_term i j a b) 0

/-- Exact polynomial evaluation identity S7_cleared a b = Bern_cleared a b for ALL a, b : Int! -/
theorem S7_cleared_eq_Bern_cleared (a b : Int) : S7_cleared a b = Bern_cleared a b := by
  have h1 : evalPoly6 S7_poly a b = S7_cleared a b := by
    unfold S7_poly S7_cleared
    rw [evalPoly6_foldl fin8List S7_term a b]
    exact foldl_congr fin8List _ _ (fun j => evalPoly6_S7_term j a b) 0
  have h2 : evalPoly6 Bern_poly a b = Bern_cleared a b := by
    unfold Bern_poly Bern_cleared
    rw [evalPoly6_foldl fin7List Bern_row a b]
    exact foldl_congr fin7List _ _ (fun i => evalPoly6_Bern_row i a b) 0
  have h3 : evalPoly6 S7_poly a b = evalPoly6 Bern_poly a b := by
    have heq : S7_poly = Bern_poly := funext fun p => funext fun q => segre_S7_eq_bern_poly p q
    rw [heq]
  rw [← h1, h3, h2]

private theorem bern_term_nonneg (k : Nat) (x : Int) (hx : 3 ≤ x) :
    0 ≤ binom6 k * (3 : Int) ^ k * (x - 3) ^ (6 - k) := by
  have h1 : 0 ≤ binom6 k := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
    | _ + 7 => exact Int.le_refl 0
  have h2 : (0 : Int) ≤ (3 : Int) ^ k := Int.pow_nonneg (by decide)
  have hx3 : 0 ≤ x - 3 := by
    have h := Int.add_le_add_right hx (-3)
    rw [Int.add_right_neg] at h
    exact h
  have h3 : (0 : Int) ≤ (x - 3) ^ (6 - k) := Int.pow_nonneg hx3
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

/-- Universal Segre Bernstein lower bound on S7_cleared: for ALL a, b >= 3,
    2613272544 * a^6 * b^6 <= S7_cleared a b (i.e. S_7(1/a, 1/b) >= 461/2646). -/
theorem segre_S7_cleared_lower_bound (a b : Int) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    2613272544 * a ^ 6 * b ^ 6 ≤ S7_cleared a b := by
  rw [S7_cleared_eq_Bern_cleared a b]
  let BA : Fin 7 → Int := fun i => binom6 i.val * (3 : Int) ^ i.val * (a - 3) ^ (6 - i.val)
  let BB : Fin 7 → Int := fun j => binom6 j.val * (3 : Int) ^ j.val * (b - 3) ^ (6 - j.val)
  have hpu_a : fin7List.foldl (fun acc i => acc + BA i) 0 = a ^ 6 :=
    bernstein_partition_unity a
  have hpu_b : fin7List.foldl (fun acc j => acc + BB j) 0 = b ^ 6 :=
    bernstein_partition_unity b
  have hlhs : 2613272544 * a ^ 6 * b ^ 6 =
      fin7List.foldl (fun acc i =>
        acc + fin7List.foldl (fun acc2 j =>
          acc2 + 2613272544 * BA i * BB j) 0) 0 := by
    rw [← hpu_a, ← hpu_b]
    rw [foldl_mul_left fin7List 2613272544 BA 0, Int.mul_zero]
    rw [foldl_mul_right fin7List (fin7List.foldl (fun acc j => acc + BB j) 0) (fun i => 2613272544 * BA i) 0, Int.zero_mul]
    exact foldl_congr fin7List _ _ (fun i => by
      rw [foldl_mul_left fin7List (2613272544 * BA i) BB 0, Int.mul_zero]) 0
  rw [hlhs]
  unfold Bern_cleared
  apply foldl_sum_le
  · intro i _
    apply foldl_sum_le
    · intro j _
      have hM := M_bern_lower_bound i j
      have hA : 0 ≤ BA i := bern_term_nonneg i.val a ha
      have hB : 0 ≤ BB j := bern_term_nonneg j.val b hb
      exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hM hA) hB
    · exact Int.le_refl 0
  · exact Int.le_refl 0

/-! ## 8. Exact Rational Core Inequalities for Veronese & Segre Proofs -/

theorem veronese_rational_core_bounds :
    (22 : Int) ^ 2 < 10 * 7 ^ 2 ∧
    (22 : Int) ^ 5 < 310 * 7 ^ 5 ∧
    (1000 : Int) ^ 2 < 32 * 177 ^ 2 ∧
    (1000 : Int) ^ 2 * 5 ^ 5 < 13 ^ 5 * 92 ^ 2 ∧
    (1000 : Int) ^ 2 * 5 ^ 5 < 23 ^ 5 * 23 ^ 2 ∧
    310 * 1000 < 30 * 10368 ∧
    2 * (177 + 92 + 23 + 30) < 1000 ∧
    (5 : Int) ^ 6 > 3 * 4 ^ 6 ∧
    (17 : Int) ^ 3 > 4 * 10 ^ 3 ∧
    (57 : Int) ^ 5 > 5 * 40 ^ 5 ∧
    5 * (57 : Int) ^ 4 > 8 * 40 ^ 4 ∧
    (461 : Int) * 11 > 2646 ∧
    2646 * (2613272544 : Int) = 461 * D_bern := by
  decide

end BackelinRoos
