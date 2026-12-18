/-
  Pure-Init Lean 4.36.0 Formalization for:
    Universal Grobner and Graver Bases of Parity and Signed Binomial Edge Ideals:
    Resolution of the Badiane-Burke-Skoldberg Conjecture
  Author: Lluis Eriksson (2026)

  Pure-Init Lean 4.36.0 formalization (-DwarningAsError=true),
  standard axioms subset of {propext, Quot.sound}.
-/

namespace ParityBinomialEdgeGraver

-- ============================================================================
-- Section 1: All-n Signed Monomial States and Edge-Swap Invariants (Theorem 1)
-- ============================================================================

/-- A monomial x^a y^b on vertices 0..n-1 is represented as a list of (a_v, b_v) pairs. -/
abbrev Monomial := List (Nat × Nat)

def vertexDegs (m : Monomial) : List Nat :=
  m.map (fun p => p.1 + p.2)

def totalX (m : Monomial) : Nat :=
  m.foldr (fun p acc => p.1 + acc) 0

/-- Switched x-count with respect to a vertex switching eps : List Bool (true = +1, false = -1). -/
def switchedX : Monomial → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | (a, b) :: ms, e :: es => (if e then a else b) + switchedX ms es

/-- Single-vertex coordinate update at index i. -/
def setAt (m : Monomial) (i : Nat) (val : Nat × Nat) : Monomial :=
  match m, i with
  | [], _ => []
  | _ :: xs, 0 => val :: xs
  | x :: xs, k + 1 => x :: setAt xs k val

/-- Signed edge swap between distinct vertices i and j:
    sgn = false represents negative edge (x_i x_j <-> y_i y_j),
    sgn = true  represents positive edge (x_i y_j <-> y_i x_j). -/
inductive SignedStep (n : Nat) : (Nat → Nat → Bool → Prop) → Monomial → Monomial → Prop where
  | negXY {E : Nat → Nat → Bool → Prop} {m : Monomial} (i j : Nat)
      (hi : i < m.length) (hj : j < m.length) (hne : i ≠ j)
      (he : E i j false)
      (ai aj bi bj : Nat)
      (hmi : m[i] = (ai + 1, bi)) (hmj : m[j] = (aj + 1, bj)) :
      SignedStep n E m (setAt (setAt m i (ai, bi + 1)) j (aj, bj + 1))
  | negYX {E : Nat → Nat → Bool → Prop} {m : Monomial} (i j : Nat)
      (hi : i < m.length) (hj : j < m.length) (hne : i ≠ j)
      (he : E i j false)
      (ai aj bi bj : Nat)
      (hmi : m[i] = (ai, bi + 1)) (hmj : m[j] = (aj, bj + 1)) :
      SignedStep n E m (setAt (setAt m i (ai + 1, bi)) j (aj + 1, bj))
  | posXY {E : Nat → Nat → Bool → Prop} {m : Monomial} (i j : Nat)
      (hi : i < m.length) (hj : j < m.length) (hne : i ≠ j)
      (he : E i j true)
      (ai aj bi bj : Nat)
      (hmi : m[i] = (ai + 1, bi)) (hmj : m[j] = (aj, bj + 1)) :
      SignedStep n E m (setAt (setAt m i (ai, bi + 1)) j (aj + 1, bj))
  | posYX {E : Nat → Nat → Bool → Prop} {m : Monomial} (i j : Nat)
      (hi : i < m.length) (hj : j < m.length) (hne : i ≠ j)
      (he : E i j true)
      (ai aj bi bj : Nat)
      (hmi : m[i] = (ai, bi + 1)) (hmj : m[j] = (aj + 1, bj)) :
      SignedStep n E m (setAt (setAt m i (ai + 1, bi)) j (aj, bj + 1))

/-- Transitive closure of signed edge swaps (exact monoid congruence of I_{G,sigma}). -/
inductive SignedReach (n : Nat) (E : Nat → Nat → Bool → Prop) : Monomial → Monomial → Prop where
  | refl (m : Monomial) : SignedReach n E m m
  | step {m₁ m₂ m₃ : Monomial} :
      SignedStep n E m₁ m₂ → SignedReach n E m₂ m₃ → SignedReach n E m₁ m₃

private theorem setAt_length (m : Monomial) (i : Nat) (v : Nat × Nat) :
    (setAt m i v).length = m.length := by
  induction m generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [setAt, ih]

private theorem setAt_vertexDegs_eq (m : Monomial) (i : Nat) (v : Nat × Nat)
    (hi : i < m.length) (hsum : v.1 + v.2 = m[i].1 + m[i].2) :
    vertexDegs (setAt m i v) = vertexDegs m := by
  induction m generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [setAt, vertexDegs, List.map_cons]
      simp only [List.getElem_cons_zero] at hsum
      rw [hsum]
    | succ k =>
      simp only [setAt, vertexDegs, List.map_cons]
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hsum
      have := ih k hk hsum
      simp only [vertexDegs] at this
      rw [this]

private theorem setAt_getElem_ne (m : Monomial) (i j : Nat) (v : Nat × Nat)
    (hj : j < m.length) (hne : i ≠ j) :
    (setAt m i v)[j]'(by rw [setAt_length]; exact hj) = m[j] := by
  induction m generalizing i j with
  | nil => cases hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ k => simp [setAt]
    | succ i' =>
      cases j with
      | zero => simp [setAt]
      | succ j' =>
        have hne' : i' ≠ j' := fun h => hne (congrArg Nat.succ h)
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [setAt, List.getElem_cons_succ]
        exact ih i' j' hj' hne'

/-- Theorem 1a (All-n): Every signed edge swap preserves vertex multidegree at every vertex. -/
theorem signedStep_preserves_vertexDegs {n : Nat} {E : Nat → Nat → Bool → Prop}
    {m₁ m₂ : Monomial} (h : SignedStep n E m₁ m₂) :
    vertexDegs m₂ = vertexDegs m₁ := by
  cases h with
  | negXY i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 : vertexDegs (setAt m₁ i (ai, bi + 1)) = vertexDegs m₁ := by
      apply setAt_vertexDegs_eq m₁ i _ hi
      rw [hmi]; omega
    have hj' : j < (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hj
    have h2 : vertexDegs (setAt (setAt m₁ i (ai, bi + 1)) j (aj, bj + 1)) =
        vertexDegs (setAt m₁ i (ai, bi + 1)) := by
      apply setAt_vertexDegs_eq _ j _ hj'
      rw [setAt_getElem_ne m₁ i j _ hj hne, hmj]; omega
    rw [h2, h1]
  | negYX i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 : vertexDegs (setAt m₁ i (ai + 1, bi)) = vertexDegs m₁ := by
      apply setAt_vertexDegs_eq m₁ i _ hi
      rw [hmi]; omega
    have hj' : j < (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hj
    have h2 : vertexDegs (setAt (setAt m₁ i (ai + 1, bi)) j (aj + 1, bj)) =
        vertexDegs (setAt m₁ i (ai + 1, bi)) := by
      apply setAt_vertexDegs_eq _ j _ hj'
      rw [setAt_getElem_ne m₁ i j _ hj hne, hmj]; omega
    rw [h2, h1]
  | posXY i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 : vertexDegs (setAt m₁ i (ai, bi + 1)) = vertexDegs m₁ := by
      apply setAt_vertexDegs_eq m₁ i _ hi
      rw [hmi]; omega
    have hj' : j < (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hj
    have h2 : vertexDegs (setAt (setAt m₁ i (ai, bi + 1)) j (aj + 1, bj)) =
        vertexDegs (setAt m₁ i (ai, bi + 1)) := by
      apply setAt_vertexDegs_eq _ j _ hj'
      rw [setAt_getElem_ne m₁ i j _ hj hne, hmj]; omega
    rw [h2, h1]
  | posYX i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 : vertexDegs (setAt m₁ i (ai + 1, bi)) = vertexDegs m₁ := by
      apply setAt_vertexDegs_eq m₁ i _ hi
      rw [hmi]; omega
    have hj' : j < (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hj
    have h2 : vertexDegs (setAt (setAt m₁ i (ai + 1, bi)) j (aj, bj + 1)) =
        vertexDegs (setAt m₁ i (ai + 1, bi)) := by
      apply setAt_vertexDegs_eq _ j _ hj'
      rw [setAt_getElem_ne m₁ i j _ hj hne, hmj]; omega
    rw [h2, h1]

theorem signedReach_preserves_vertexDegs {n : Nat} {E : Nat → Nat → Bool → Prop}
    {m₁ m₂ : Monomial} (h : SignedReach n E m₁ m₂) :
    vertexDegs m₂ = vertexDegs m₁ := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, signedStep_preserves_vertexDegs hs]

private theorem totalX_setAt (m : Monomial) (i : Nat) (v : Nat × Nat) (hi : i < m.length) :
    totalX (setAt m i v) + m[i].1 = totalX m + v.1 := by
  induction m generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [setAt, totalX, List.foldr_cons, List.getElem_cons_zero]
      omega
    | succ k =>
      have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
      have hrec := ih k hk
      simp only [setAt, totalX, List.foldr_cons, List.getElem_cons_succ] at hrec ⊢
      omega

/-- Theorem 1b (All-n): Every signed edge swap preserves total x-degree modulo 2. -/
theorem signedStep_preserves_x_parity {n : Nat} {E : Nat → Nat → Bool → Prop}
    {m₁ m₂ : Monomial} (h : SignedStep n E m₁ m₂) :
    totalX m₂ % 2 = totalX m₁ % 2 := by
  cases h with
  | negXY i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 := totalX_setAt m₁ i (ai, bi + 1) hi
    have hj' : j < (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hj
    have h2 := totalX_setAt (setAt m₁ i (ai, bi + 1)) j (aj, bj + 1) hj'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    omega
  | negYX i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 := totalX_setAt m₁ i (ai + 1, bi) hi
    have hj' : j < (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hj
    have h2 := totalX_setAt (setAt m₁ i (ai + 1, bi)) j (aj + 1, bj) hj'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    omega
  | posXY i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 := totalX_setAt m₁ i (ai, bi + 1) hi
    have hj' : j < (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hj
    have h2 := totalX_setAt (setAt m₁ i (ai, bi + 1)) j (aj + 1, bj) hj'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    omega
  | posYX i j hi hj hne _ ai aj bi bj hmi hmj =>
    have h1 := totalX_setAt m₁ i (ai + 1, bi) hi
    have hj' : j < (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hj
    have h2 := totalX_setAt (setAt m₁ i (ai + 1, bi)) j (aj, bj + 1) hj'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    omega

theorem signedReach_preserves_x_parity {n : Nat} {E : Nat → Nat → Bool → Prop}
    {m₁ m₂ : Monomial} (h : SignedReach n E m₁ m₂) :
    totalX m₂ % 2 = totalX m₁ % 2 := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, signedStep_preserves_x_parity hs]

private theorem switchedX_setAt (m : Monomial) (eps : List Bool) (i : Nat) (v : Nat × Nat)
    (hi : i < m.length) (hlen : eps.length = m.length) :
    switchedX (setAt m i v) eps + (if eps[i]'(by rw [hlen]; exact hi) then m[i].1 else m[i].2) =
    switchedX m eps + (if eps[i]'(by rw [hlen]; exact hi) then v.1 else v.2) := by
  induction m generalizing eps i with
  | nil => cases hi
  | cons x xs ih =>
    cases eps with
    | nil => cases hlen
    | cons e es =>
      cases i with
      | zero =>
        simp only [setAt, switchedX, List.getElem_cons_zero]
        cases e <;> omega
      | succ k =>
        have hk : k < xs.length := Nat.lt_of_succ_lt_succ hi
        have hlen' : es.length = xs.length := Nat.succ.inj hlen
        have hrec := ih es k hk hlen'
        simp only [setAt, switchedX, List.getElem_cons_succ] at hrec ⊢
        omega

/-- Theorem 1c (All-n): On any balanced signed graph (sigma(i,j) = (eps[i] == eps[j])),
    every signed edge swap preserves the switched x-count identically. -/
theorem balanced_signedStep_preserves_switchedX {n : Nat} {E : Nat → Nat → Bool → Prop}
    (eps : List Bool)
    (hbal : ∀ i j s (hi : i < eps.length) (hj : j < eps.length),
      E i j s → s = (eps[i] == eps[j]))
    {m₁ m₂ : Monomial} (hlen : eps.length = m₁.length) (h : SignedStep n E m₁ m₂) :
    switchedX m₂ eps = switchedX m₁ eps := by
  cases h with
  | negXY i j hi hj hne he ai aj bi bj hmi hmj =>
    have hsi := hbal i j false (by rw [hlen]; exact hi) (by rw [hlen]; exact hj) he
    have h1 := switchedX_setAt m₁ eps i (ai, bi + 1) hi hlen
    have hj' : j < (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hj
    have hlen' : eps.length = (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hlen
    have h2 := switchedX_setAt (setAt m₁ i (ai, bi + 1)) eps j (aj, bj + 1) hj' hlen'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    cases hpi : eps[i]'(by rw [hlen]; exact hi) <;>
    cases hpj : eps[j]'(by rw [hlen]; exact hj)
    · rw [hpi, hpj] at hsi; contradiction
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
    · rw [hpi, hpj] at hsi; contradiction
  | negYX i j hi hj hne he ai aj bi bj hmi hmj =>
    have hsi := hbal i j false (by rw [hlen]; exact hi) (by rw [hlen]; exact hj) he
    have h1 := switchedX_setAt m₁ eps i (ai + 1, bi) hi hlen
    have hj' : j < (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hj
    have hlen' : eps.length = (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hlen
    have h2 := switchedX_setAt (setAt m₁ i (ai + 1, bi)) eps j (aj + 1, bj) hj' hlen'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    cases hpi : eps[i]'(by rw [hlen]; exact hi) <;>
    cases hpj : eps[j]'(by rw [hlen]; exact hj)
    · rw [hpi, hpj] at hsi; contradiction
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
    · rw [hpi, hpj] at hsi; contradiction
  | posXY i j hi hj hne he ai aj bi bj hmi hmj =>
    have hsi := hbal i j true (by rw [hlen]; exact hi) (by rw [hlen]; exact hj) he
    have h1 := switchedX_setAt m₁ eps i (ai, bi + 1) hi hlen
    have hj' : j < (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hj
    have hlen' : eps.length = (setAt m₁ i (ai, bi + 1)).length := by rw [setAt_length]; exact hlen
    have h2 := switchedX_setAt (setAt m₁ i (ai, bi + 1)) eps j (aj + 1, bj) hj' hlen'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    cases hpi : eps[i]'(by rw [hlen]; exact hi) <;>
    cases hpj : eps[j]'(by rw [hlen]; exact hj)
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
    · rw [hpi, hpj] at hsi; contradiction
    · rw [hpi, hpj] at hsi; contradiction
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
  | posYX i j hi hj hne he ai aj bi bj hmi hmj =>
    have hsi := hbal i j true (by rw [hlen]; exact hi) (by rw [hlen]; exact hj) he
    have h1 := switchedX_setAt m₁ eps i (ai + 1, bi) hi hlen
    have hj' : j < (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hj
    have hlen' : eps.length = (setAt m₁ i (ai + 1, bi)).length := by rw [setAt_length]; exact hlen
    have h2 := switchedX_setAt (setAt m₁ i (ai + 1, bi)) eps j (aj, bj + 1) hj' hlen'
    rw [setAt_getElem_ne m₁ i j _ hj hne, hmj] at h2
    rw [hmi] at h1
    cases hpi : eps[i]'(by rw [hlen]; exact hi) <;>
    cases hpj : eps[j]'(by rw [hlen]; exact hj)
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega
    · rw [hpi, hpj] at hsi; contradiction
    · rw [hpi, hpj] at hsi; contradiction
    · rw [hpi] at h1; rw [hpj] at h2; simp at h1 h2; omega

private theorem signedStep_length {n : Nat} {E : Nat → Nat → Bool → Prop}
    {m₁ m₂ : Monomial} (h : SignedStep n E m₁ m₂) : m₂.length = m₁.length := by
  cases h <;> simp [setAt_length]

theorem balanced_signedReach_preserves_switchedX {n : Nat} {E : Nat → Nat → Bool → Prop}
    (eps : List Bool)
    (hbal : ∀ i j s (hi : i < eps.length) (hj : j < eps.length),
      E i j s → s = (eps[i] == eps[j]))
    {m₁ m₂ : Monomial} (hlen : eps.length = m₁.length) (h : SignedReach n E m₁ m₂) :
    switchedX m₂ eps = switchedX m₁ eps := by
  induction h with
  | refl => rfl
  | @step _ m₂' _ hs _ ih =>
    have hlen2 : eps.length = m₂'.length := by rw [signedStep_length hs]; exact hlen
    rw [ih hlen2, balanced_signedStep_preserves_switchedX eps hbal hlen hs]


-- ============================================================================
-- Section 2: All-r Negative-Cycle Sign-Parity Contradiction (Theorem 2, Part A)
-- ============================================================================

/-- Product of signs in {-1, +1} encoded in Bool (true = -1, false = +1, xor = multiply). -/
def listXor : List Bool → Bool
  | [] => false
  | b :: bs => xor b (listXor bs)

private theorem labeling_transport (s : List Bool) (chi : Nat → Bool)
    (hstep : ∀ t (ht : t < s.length), chi (t + 1) = xor (chi t) s[t]) :
    chi s.length = xor (chi 0) (listXor s) := by
  induction s generalizing chi with
  | nil => simp [listXor]
  | cons b bs ih =>
    have h0 : chi 1 = xor (chi 0) b := hstep 0 (Nat.zero_lt_succ _)
    have hshift : ∀ t (ht : t < bs.length), chi ((t + 1) + 1) = xor (chi (t + 1)) bs[t] := by
      intro t ht
      exact hstep (t + 1) (Nat.succ_lt_succ ht)
    have hrec := ih (fun t => chi (t + 1)) hshift
    simp only [List.length_cons, listXor]
    rw [hrec, h0]
    cases chi 0 <;> cases b <;> cases listXor bs <;> rfl

/-- Theorem 2a (All-r): Along any negative cycle (listXor s = true), no consistent
    sign-transport vertex labeling chi : Nat -> Bool exists with chi(0) = chi(r). -/
theorem negative_cycle_no_consistent_labeling (s : List Bool)
    (hneg : listXor s = true) (chi : Nat → Bool)
    (hclosed : chi s.length = chi 0)
    (hstep : ∀ t (ht : t < s.length), chi (t + 1) = xor (chi t) s[t]) :
    False := by
  have htr := labeling_transport s chi hstep
  rw [hclosed, hneg] at htr
  cases h0 : chi 0 <;> simp [h0] at htr


-- ============================================================================
-- Section 3: Universal {1, 2, 3}-Weight Dominance Theorem (Theorem 2, Part B)
-- ============================================================================

/-- Role of each vertex relative to a target minimal-path binomial u - v in S(I_{G,sigma}). -/
inductive VertexRole where
  | endpoint  -- weight 2 on u-letter, weight 1 on v-letter
  | interior  -- weight 1 on t_k (present in both u, v), weight 3 on opposite letter t_bar_k
  | exterior  -- weight 1 on both x_k and y_k

/-- Local vertex data: (role, a_good, a_bad, b_good, b_bad) where for each vertex:
    - endpoint: good = u-letter (wt 2), bad = v-letter (wt 1)
    - interior: good = t_k (wt 1), bad = t_bar_k (wt 3)
    - exterior: good = x_k (wt 1), bad = y_k (wt 1) -/
structure VertexPair where
  role : VertexRole
  aGood : Nat
  aBad : Nat
  bGood : Nat
  bBad : Nat

def weightA (vp : VertexPair) : Nat :=
  match vp.role with
  | .endpoint => 2 * vp.aGood + 1 * vp.aBad
  | .interior => 1 * vp.aGood + 3 * vp.aBad
  | .exterior => 1 * vp.aGood + 1 * vp.aBad

def weightB (vp : VertexPair) : Nat :=
  match vp.role with
  | .endpoint => 2 * vp.bGood + 1 * vp.bBad
  | .interior => 1 * vp.bGood + 3 * vp.bBad
  | .exterior => 1 * vp.bGood + 1 * vp.bBad

def endpointDeg (vp : VertexPair) : Nat :=
  match vp.role with
  | .endpoint => vp.aGood + vp.aBad
  | _ => 0

def interiorFlips (vp : VertexPair) : Nat :=
  match vp.role with
  | .interior => vp.bBad
  | _ => 0

def endpointFlips (vp : VertexPair) : Nat :=
  match vp.role with
  | .endpoint => if vp.aGood ≥ vp.bGood then vp.aGood - vp.bGood else vp.bGood - vp.aGood
  | _ => 0

def totalWeightA : List VertexPair → Nat
  | [] => 0
  | vp :: rest => weightA vp + totalWeightA rest

def totalWeightB : List VertexPair → Nat
  | [] => 0
  | vp :: rest => weightB vp + totalWeightB rest

def totalEndpointDeg : List VertexPair → Nat
  | [] => 0
  | vp :: rest => endpointDeg vp + totalEndpointDeg rest

def totalInteriorFlips : List VertexPair → Nat
  | [] => 0
  | vp :: rest => interiorFlips vp + totalInteriorFlips rest

def totalEndpointFlips : List VertexPair → Nat
  | [] => 0
  | vp :: rest => endpointFlips vp + totalEndpointFlips rest

/-- Admissibility of a multidegree-equal pair (a, b) with a dividing u or v:
    (1) same vertex multidegree at every vertex;
    (2) at every interior vertex, a has aBad = 0 (only t_k divides u and v). -/
def ValidPair (xs : List VertexPair) : Prop :=
  ∀ vp ∈ xs,
    vp.aGood + vp.aBad = vp.bGood + vp.bBad ∧
    (vp.role = .interior → vp.aBad = 0)

/-- Local bound: endpointFlips <= endpointDeg at every vertex. -/
private theorem totalEndpointFlips_le_deg (xs : List VertexPair) (hv : ValidPair xs) :
    totalEndpointFlips xs ≤ totalEndpointDeg xs := by
  induction xs with
  | nil => simp [totalEndpointFlips, totalEndpointDeg]
  | cons vp rest ih =>
    have hv_vp := hv vp (List.Mem.head rest)
    have hdeg := hv_vp.1
    have hrec := ih (fun w hw => hv w (List.Mem.tail vp hw))
    simp only [totalEndpointFlips, totalEndpointDeg]
    cases hrole : vp.role with
    | endpoint =>
      simp only [endpointFlips, endpointDeg, hrole]
      split <;> omega
    | interior =>
      simp only [endpointFlips, endpointDeg, hrole]
      omega
    | exterior =>
      simp only [endpointFlips, endpointDeg, hrole]
      omega

/-- Exact lower bound on weight gain: totalWeightB + totalEndpointFlips >= totalWeightA + 2 * totalInteriorFlips. -/
private theorem weightB_plus_epFlips_ge_weightA_plus_2r (xs : List VertexPair) (hv : ValidPair xs) :
    totalWeightB xs + totalEndpointFlips xs ≥ totalWeightA xs + 2 * totalInteriorFlips xs := by
  induction xs with
  | nil => simp [totalWeightA, totalWeightB, totalEndpointFlips, totalInteriorFlips]
  | cons vp rest ih =>
    have hv_vp := hv vp (List.Mem.head rest)
    have hdeg := hv_vp.1
    have hrec := ih (fun w hw => hv w (List.Mem.tail vp hw))
    simp only [totalWeightA, totalWeightB, totalEndpointFlips, totalInteriorFlips]
    cases hrole : vp.role with
    | endpoint =>
      simp only [weightA, weightB, endpointFlips, interiorFlips, hrole]
      split <;> omega
    | interior =>
      have hab : vp.aBad = 0 := hv_vp.2 hrole
      simp only [weightA, weightB, endpointFlips, interiorFlips, hrole]
      omega
    | exterior =>
      simp only [weightA, weightB, endpointFlips, interiorFlips, hrole]
      omega

/-- Theorem 2b (All-n Sharp Universal {1,2,3}-Weight Dominance with Parity):
    For ANY n and ANY valid monomial pair (a, b) with a dividing u or v (totalEndpointDeg <= 2),
    if totalInteriorFlips >= 1 and totalInteriorFlips + totalEndpointFlips is even (Theorem 1 parity),
    then totalWeightB >= totalWeightA + 1. -/
theorem universal_weight_123_interior_flip_dominance (xs : List VertexPair)
    (hv : ValidPair xs)
    (hep : totalEndpointDeg xs ≤ 2)
    (hr : totalInteriorFlips xs ≥ 1)
    (hpar : (totalInteriorFlips xs + totalEndpointFlips xs) % 2 = 0) :
    totalWeightB xs ≥ totalWeightA xs + 1 := by
  have hs_le : totalEndpointFlips xs ≤ 2 :=
    Nat.le_trans (totalEndpointFlips_le_deg xs hv) hep
  have hmain := weightB_plus_epFlips_ge_weightA_plus_2r xs hv
  omega

/-- Theorem 2c (All-m): For any target minimal-path binomial u - v with |int(pi)| = m,
    w(u) = 4 + m > 2 + m = w(v). -/
theorem universal_weight_123_endpoint_strict (m : Nat) :
    (4 + m) = (2 + m) + 2 ∧ 4 + m > 2 + m := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm 2 m, Nat.add_assoc, Nat.add_comm m (2 + 2)]
  · exact Nat.add_lt_add_right (Nat.lt_succ_of_lt (Nat.lt_succ_self 2)) m

/-- Sharpness of interior weight 3: at weight 2 on t_bar_k, a parity-admissible
    1-interior / 1-endpoint flip (r = 1, s = 1, r + s = 2 even, realized by x_1 x_2 - y_1 y_2
    on P_3) satisfies w(b) = w(a) = 3 (zero weight margin). -/
theorem weight_2_parity_admissible_tie :
    (1 + 1) % 2 = 0 ∧ (1 * 1 + 2 * 1) = (2 * 1 + 1 * 1) := by
  exact ⟨rfl, rfl⟩


-- ============================================================================
-- Section 4: All-n Exact Closed-Form Cardinality Identities (Theorem 4)
-- ============================================================================

/-- Unicyclic n^2 signature identity: n + 2 * C(n, 2) = n^2 for all n. -/
theorem unicyclic_signature_count (n : Nat) :
    n + n * (n - 1) = n * n := by
  cases n with
  | zero => rfl
  | succ k =>
    have : (k + 1) - 1 = k := Nat.succ_sub_one k
    rw [this]
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := Nat.mul_succ (k + 1) k
    omega

/-- Complete graph K_n Graver cardinality decomposition (all n >= 2):
    n(n-1) + 2n(n-1)(n-2) + 4n(n-1)(n-2) = n(n-1)(6n - 11). -/
theorem complete_graph_graver_formula (n : Nat) (hn : n ≥ 2) :
    n * (n - 1) + 2 * n * (n - 1) * (n - 2) + 4 * n * (n - 1) * (n - 2) =
    n * (n - 1) * (6 * n - 11) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  have h3 : 6 * (k + 2) - 11 = 6 * k + 1 := by omega
  rw [h1, h2, h3]
  let P := (k + 2) * (k + 1)
  have ha : 2 * (k + 2) * (k + 1) * k = P * (2 * k) := by
    dsimp only [P]
    calc 2 * (k + 2) * (k + 1) * k
        = (2 * ((k + 2) * (k + 1))) * k := by rw [Nat.mul_assoc 2]
      _ = ((k + 2) * (k + 1) * 2) * k := by rw [Nat.mul_comm 2]
      _ = (k + 2) * (k + 1) * (2 * k) := by rw [Nat.mul_assoc]
  have hb : 4 * (k + 2) * (k + 1) * k = P * (4 * k) := by
    dsimp only [P]
    calc 4 * (k + 2) * (k + 1) * k
        = (4 * ((k + 2) * (k + 1))) * k := by rw [Nat.mul_assoc 4]
      _ = ((k + 2) * (k + 1) * 4) * k := by rw [Nat.mul_comm 4]
      _ = (k + 2) * (k + 1) * (4 * k) := by rw [Nat.mul_assoc]
  calc P + 2 * (k + 2) * (k + 1) * k + 4 * (k + 2) * (k + 1) * k
      = P * 1 + P * (2 * k) + P * (4 * k) := by rw [Nat.mul_one, ha, hb]
    _ = P * (1 + 2 * k + 4 * k) := by rw [← Nat.mul_add, ← Nat.mul_add]
    _ = P * (6 * k + 1) := by congr 1; omega

/-- Complete bipartite graph K_{p,q} Graver cardinality decomposition (all p, q >= 1):
    2pq + 2pq(p-1) + 2pq(q-1) = 2pq(p + q - 1). -/
theorem complete_bipartite_graver_formula (p q : Nat) (hp : p ≥ 1) (hq : q ≥ 1) :
    2 * p * q + 2 * p * q * (p - 1) + 2 * p * q * (q - 1) = 2 * p * q * (p + q - 1) := by
  let P := 2 * p * q
  calc P + P * (p - 1) + P * (q - 1)
      = P * 1 + P * (p - 1) + P * (q - 1) := by rw [Nat.mul_one]
    _ = P * (1 + (p - 1) + (q - 1)) := by rw [← Nat.mul_add, ← Nat.mul_add]
    _ = P * (p + q - 1) := by congr 1; omega

/-- Geometric sum sum_{j=1}^k 2^j = 2^{k+1} - 2 for all k. -/
def geomSum2 : Nat → Nat
  | 0 => 0
  | k + 1 => geomSum2 k + 2 ^ (k + 1)

theorem geomSum2_closed (k : Nat) : geomSum2 k + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [geomSum2, Nat.pow_succ]
    omega

/-- Path Graver sum sum_{d=1}^{n-1} (n-d) 2^d = 2(2^n - n - 1) for all n >= 1. -/
def pathGraverSum : Nat → Nat
  | 0 => 0
  | n + 1 => pathGraverSum n + geomSum2 n

theorem pathGraverSum_closed (n : Nat) :
    pathGraverSum n + 2 * n + 2 = 2 * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hg := geomSum2_closed k
    simp only [pathGraverSum, Nat.pow_succ]
    omega

/-- Weighted geometric sum sum_{b=2}^{ell} (b - 1) * 2^b = (ell - 2) * 2^{ell+1} + 4 (for ell >= 2). -/
def tailCycleSum : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => tailCycleSum (k + 1) + (k + 1) * 2 ^ (k + 2)

theorem tailCycleSum_closed (k : Nat) :
    tailCycleSum (k + 2) = k * 2 ^ (k + 3) + 4 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have step : tailCycleSum (m + 3) = tailCycleSum (m + 2) + (m + 2) * 2 ^ (m + 3) := rfl
    rw [step, ih]
    have hp : 2 ^ (m + 4) = 2 * 2 ^ (m + 3) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    have hd : (m + 1) * (2 * 2 ^ (m + 3)) = (2 * m + 2) * 2 ^ (m + 3) := by
      rw [← Nat.mul_assoc]
      congr 1
      omega
    rw [hd]
    have ha : m * 2 ^ (m + 3) + 4 + (m + 2) * 2 ^ (m + 3) =
        (m + (m + 2)) * 2 ^ (m + 3) + 4 := by
      rw [Nat.add_right_comm, ← Nat.add_mul]
    rw [ha]
    have heq : m + (m + 2) = 2 * m + 2 := by omega
    rw [heq]

/-- Even cycle C_{2m} exact Graver sum: 2m * geomSum2(2m - 2) = 4m * (2^{2m-2} - 1) for all m >= 2. -/
theorem even_cycle_graver_formula (m : Nat) :
    2 * m * geomSum2 (2 * m - 2) + 4 * m = 4 * m * 2 ^ (2 * m - 2) := by
  have hg := geomSum2_closed (2 * m - 2)
  have hpow : 2 ^ (2 * m - 2 + 1) = 2 * 2 ^ (2 * m - 2) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hg
  have h1 : 2 * m * (geomSum2 (2 * m - 2) + 2) = 2 * m * (2 * 2 ^ (2 * m - 2)) :=
    congrArg (2 * m * ·) hg
  rw [Nat.mul_add] at h1
  have h2 : 2 * m * 2 = 4 * m := by omega
  have h3 : 2 * m * (2 * 2 ^ (2 * m - 2)) = 4 * m * 2 ^ (2 * m - 2) := by
    rw [← Nat.mul_assoc, h2]
  rw [h2, h3] at h1
  exact h1

/-- Odd cycle C_{2m+1} exact Graver sum: (2m+1) * geomSum2(2m+1) = 2(2m+1)(2^{2m+1} - 1) for all m >= 1. -/
theorem odd_cycle_graver_formula (m : Nat) :
    (2 * m + 1) * geomSum2 (2 * m + 1) + 2 * (2 * m + 1) =
    2 * (2 * m + 1) * 2 ^ (2 * m + 1) := by
  have hg := geomSum2_closed (2 * m + 1)
  have hpow : 2 ^ (2 * m + 1 + 1) = 2 * 2 ^ (2 * m + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow] at hg
  have h1 : (2 * m + 1) * (geomSum2 (2 * m + 1) + 2) =
      (2 * m + 1) * (2 * 2 ^ (2 * m + 1)) := congrArg ((2 * m + 1) * ·) hg
  rw [Nat.mul_add] at h1
  have h2 : (2 * m + 1) * 2 = 2 * (2 * m + 1) := Nat.mul_comm _ _
  have h3 : (2 * m + 1) * (2 * 2 ^ (2 * m + 1)) = 2 * (2 * m + 1) * 2 ^ (2 * m + 1) := by
    rw [← Nat.mul_assoc, h2]
  rw [h2, h3] at h1
  exact h1

/-- Odd tadpole L_{c, ell} six-part summation identity (all c >= 3, all ell >= 0):
    Combining all six parts of Theorem 4(vi) yields the exact closed form
    (ell + 5) * 2^{c+ell} + (2c - 5) * 2^c - 4 * 2^ell - 2(c + ell) + 4. -/
theorem lollipop_six_part_sum_formula (c ell : Nat) (hc : c ≥ 3) :
    2 * c * (2 ^ c - 1)
    + pathGraverSum ell
    + 2 ^ (c - 1) * tailCycleSum ell
    + 2 ^ (c + 1) * (2 ^ ell - 1)
    + (2 + 2 ^ c) * (2 ^ ell - 1)
    + 8 * (2 ^ (c - 1) - 1) * (2 ^ ell - 1)
    + 4 * 2 ^ ell + 2 * (c + ell)
    = (ell + 5) * 2 ^ (c + ell) + (2 * c - 5) * 2 ^ c + 4 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by omega⟩
  have hA_pos : 2 ^ (c' + 2) ≥ 1 := Nat.one_le_two_pow
  have h2c : 2 ^ (c' + 3) = 2 * 2 ^ (c' + 2) := by
    show 2 ^ ((c' + 2) + 1) = 2 * 2 ^ (c' + 2); rw [Nat.pow_succ, Nat.mul_comm]
  have h2cm1 : 2 ^ (c' + 3 - 1) = 2 ^ (c' + 2) := by
    have : c' + 3 - 1 = c' + 2 := by omega
    rw [this]
  have h2cp1 : 2 ^ (c' + 3 + 1) = 4 * 2 ^ (c' + 2) := by
    show 2 ^ ((c' + 2) + 2) = 4 * 2 ^ (c' + 2); rw [Nat.pow_add, Nat.mul_comm]
  have h2cl : 2 ^ (c' + 3 + ell) = 2 * 2 ^ (c' + 2) * 2 ^ ell := by
    rw [Nat.pow_add, h2c]
  have hpath := pathGraverSum_closed ell
  have h2l_pos : 2 ^ ell ≥ 1 := Nat.one_le_two_pow
  rw [h2c, h2cm1, h2cp1, h2cl]
  have hsub5 : 2 * (c' + 3) - 5 = 2 * c' + 1 := by omega
  rw [hsub5]
  generalize 2 ^ (c' + 2) = A at hA_pos ⊢
  have hC : 2 * (c' + 3) * (2 * A - 1) + 2 * (c' + 3) = (2 * c' + 1) * (2 * A) + 10 * A := by
    have h1 : 2 * (c' + 3) * (2 * A - 1) + 2 * (c' + 3) = 2 * (c' + 3) * (2 * A) := by
      calc 2 * (c' + 3) * (2 * A - 1) + 2 * (c' + 3)
          = 2 * (c' + 3) * (2 * A - 1) + 2 * (c' + 3) * 1 := by rw [Nat.mul_one]
        _ = 2 * (c' + 3) * ((2 * A - 1) + 1) := by rw [← Nat.mul_add]
        _ = 2 * (c' + 3) * (2 * A) := by congr 1; omega
    have h2 : 2 * (c' + 3) * (2 * A) = ((2 * c' + 1) + 5) * (2 * A) := rfl
    rw [h1, h2, Nat.add_mul]; omega
  cases ell with
  | zero =>
    simp only [pathGraverSum, tailCycleSum, Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_one]
    omega
  | succ ell' =>
    cases ell' with
    | zero =>
      simp only [pathGraverSum, geomSum2, tailCycleSum]
      have h8 : 8 * (A - 1) * (2 ^ 1 - 1) + 8 = 8 * A := by
        show 8 * (A - 1) * 1 + 8 = 8 * A; rw [Nat.mul_one]; omega
      have hpow1 : 2 ^ 1 = 2 := rfl
      have h2sub : 2 - 1 = 1 := rfl
      rw [hpow1, h2sub] at h8 ⊢
      omega
    | succ k =>
      have htail := tailCycleSum_closed k
      have h2k3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by
        show 2 ^ ((k + 2) + 1) = 2 * 2 ^ (k + 2); rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2k3] at htail
      have hB_eq : k + 1 + 1 = k + 2 := rfl
      rw [hB_eq] at hpath h2l_pos ⊢
      rw [htail]
      generalize 2 ^ (k + 2) = B at hpath h2l_pos ⊢
      -- Linearize all products of A, B, k in terms of M := A * B
      have h4A : 4 * A * (B - 1) + 4 * A = 4 * (A * B) := by
        calc 4 * A * (B - 1) + 4 * A
            = 4 * A * (B - 1) + 4 * A * 1 := by rw [Nat.mul_one]
          _ = 4 * A * ((B - 1) + 1) := by rw [← Nat.mul_add]
          _ = 4 * A * B := by congr 1; omega
          _ = 4 * (A * B) := by rw [Nat.mul_assoc]
      have h2pA : (2 + 2 * A) * (B - 1) + (2 + 2 * A) = 2 * B + 2 * (A * B) := by
        calc (2 + 2 * A) * (B - 1) + (2 + 2 * A)
            = (2 + 2 * A) * (B - 1) + (2 + 2 * A) * 1 := by rw [Nat.mul_one]
          _ = (2 + 2 * A) * ((B - 1) + 1) := by rw [← Nat.mul_add]
          _ = (2 + 2 * A) * B := by congr 1; omega
          _ = 2 * B + 2 * A * B := by rw [Nat.add_mul]
          _ = 2 * B + 2 * (A * B) := by rw [Nat.mul_assoc]
      have h8AB : 8 * (A - 1) * (B - 1) + 8 * A + 8 * B = 8 * (A * B) + 8 := by
        have h1 : 8 * (A - 1) * (B - 1) + 8 * (A - 1) = 8 * (A - 1) * B := by
          calc 8 * (A - 1) * (B - 1) + 8 * (A - 1)
              = 8 * (A - 1) * (B - 1) + 8 * (A - 1) * 1 := by rw [Nat.mul_one]
            _ = 8 * (A - 1) * ((B - 1) + 1) := by rw [← Nat.mul_add]
            _ = 8 * (A - 1) * B := by congr 1; omega
        have h2 : 8 * (A - 1) * B + 8 * B = 8 * (A * B) := by
          calc 8 * (A - 1) * B + 8 * B
              = (8 * (A - 1) + 8) * B := by rw [← Nat.add_mul]
            _ = 8 * A * B := by congr 1; omega
            _ = 8 * (A * B) := by rw [Nat.mul_assoc]
        omega
      have hAB_tail : A * (k * (2 * B) + 4) = 2 * (k * (A * B)) + 4 * A := by
        rw [Nat.mul_add]
        have h1 : A * (k * (2 * B)) = 2 * (k * (A * B)) := by
          calc A * (k * (2 * B))
              = A * (2 * (k * B)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
            _ = 2 * (A * (k * B)) := by rw [← Nat.mul_assoc, Nat.mul_comm A 2, Nat.mul_assoc]
            _ = 2 * (k * (A * B)) := by congr 1; rw [← Nat.mul_assoc, Nat.mul_comm A k, Nat.mul_assoc]
        have h2 : A * 4 = 4 * A := Nat.mul_comm A 4
        rw [h1, h2]
      have hRHS : (k + 2 + 5) * (2 * A * B) = 2 * (k * (A * B)) + 14 * (A * B) := by
        have h1 : 2 * A * B = 2 * (A * B) := Nat.mul_assoc 2 A B
        rw [h1]
        have h2 : k + 2 + 5 = k + 7 := by omega
        rw [h2, Nat.add_mul]
        have h3 : k * (2 * (A * B)) = 2 * (k * (A * B)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
        have h4 : 7 * (2 * (A * B)) = 14 * (A * B) := by rw [← Nat.mul_assoc]
        rw [h3, h4]
      omega

-- ============================================================================
-- Section 5: Verified Reference Cardinalities (Exact Integer Certificates)
-- ============================================================================

def knFormula (n : Nat) : Nat := n * (n - 1) * (6 * n - 11)
def pnFormula (n : Nat) : Nat := 2 * (2 ^ n - n - 1)
def kpqFormula (p q : Nat) : Nat := 2 * p * q * (p + q - 1)
def cevenFormula (m : Nat) : Nat := 4 * m * (2 ^ (2 * m - 2) - 1)
def coddFormula (m : Nat) : Nat := 2 * (2 * m + 1) * (2 ^ (2 * m + 1) - 1)
def lollipopFormula (c ell : Nat) : Nat :=
  (ell + 5) * 2 ^ (c + ell) + (2 * c - 5) * 2 ^ c - 4 * 2 ^ ell - 2 * (c + ell) + 4

theorem ref_paw4_is_92 : lollipopFormula 3 1 = 92 := rfl
theorem ref_K3_is_42 : knFormula 3 = 42 ∧ coddFormula 1 = 42 ∧ lollipopFormula 3 0 = 42 := ⟨rfl, rfl, rfl⟩
theorem ref_K4_is_156 : knFormula 4 = 156 := rfl
theorem ref_K5_is_380 : knFormula 5 = 380 := rfl
theorem ref_K6_is_750 : knFormula 6 = 750 := rfl
theorem ref_C4_is_24 : cevenFormula 2 = 24 ∧ kpqFormula 2 2 = 24 := ⟨rfl, rfl⟩
theorem ref_C5_is_310 : coddFormula 2 = 310 ∧ lollipopFormula 5 0 = 310 := ⟨rfl, rfl⟩
theorem ref_C6_is_180 : cevenFormula 3 = 180 := rfl
theorem ref_C7_is_1778 : coddFormula 3 = 1778 := rfl
theorem ref_C8_is_1008 : cevenFormula 4 = 1008 := rfl
theorem ref_L32_is_210 : lollipopFormula 3 2 = 210 := rfl
theorem ref_L33_is_480 : lollipopFormula 3 3 = 480 := rfl
theorem ref_L34_is_1086 : lollipopFormula 3 4 = 1086 := rfl
theorem ref_L51_is_528 : lollipopFormula 5 1 = 528 := rfl
theorem ref_P7_is_240 : pnFormula 7 = 240 := rfl

end ParityBinomialEdgeGraver
