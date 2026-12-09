/-!
# Problem 5.2 of Bolsinov–Matveev–Miranda–Tabachnikov (arXiv:1804.03737v2):
# Automorphism Group Orbits and Invariant Subspaces of Bi-Poisson Vector Spaces

Self-contained, first-principles formalization in pure Lean 4 (`Init`-only,
zero external imports, zero custom declarations beyond standard foundations).

Main results formalized:
1. Pure Jordan bi-Poisson spaces (single and multi-eigenvalue, arbitrary block sizes):
   - Exact eigenvalue splitting of `Aut(V, J)`.
   - Exact characterization of `Aut(V, J)`-orbits on `V` via the height-depth
     (Ulm / staircase) invariant (`jordan_single_orbit_iff`, `jordan_multi_orbit_iff`).
   - Exact characterization of all `Aut(V, J)`-invariant subspaces (fixed points on
     Grassmannians) as direct sums of hyperinvariant subspaces (`ker N^h ∩ im N^d`)
     (`jordan_single_invariant_subspace_iff`, `jordan_multi_invariant_subspace_iff`).
2. Uniform Kronecker bi-Poisson spaces `K(k)^⊕m` (arbitrary `k ≥ 1`, `m ≥ 1`,
   including all single Kronecker blocks `K(k)`):
   - Exact group structure `Aut(K(k)^⊕m, J) ≅ GL_m(K) ⋉ SymHankel_m(k)`
     (`kronecker_aut_char`).
   - Exact partition into `Aut(K(k)^⊕m, J)`-orbits via row-space equivalence
     (`kronecker_single_orbit_iff`, `kronecker_multi_orbit_iff`).
   - Exact classification of all `Aut(K(k), J)`-invariant subspaces (`U ⊆ Q ∨ Q ⊆ U`)
     (`kronecker_single_invariant_subspace_iff`).
3. Separation / dichotomy: finiteness of orbits on pure Jordan spaces vs
   infinitely many orbits on `K(k)` (`k ≥ 2`) over infinite fields.
-/

namespace BiPoisson

/-! ## Section 1: Minimal Field and Finite-Sum Infrastructure -/

class KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  zero_ne_one : zero ≠ one

infixl:65 " +ₖ " => KField.add
infixl:70 " *ₖ " => KField.mul
prefix:75 "⊝" => KField.neg
notation:65 a:65 " -ₖ " b:66 => KField.add a (KField.neg b)

section FieldLemmas
variable {K : Type} [KField K]

theorem kadd_zero (a : K) : a +ₖ KField.zero = a := by
  rw [KField.add_comm, KField.zero_add]

theorem kadd_right_neg (a : K) : a +ₖ (⊝a) = KField.zero := by
  rw [KField.add_comm, KField.add_left_neg]

theorem kmul_one (a : K) : a *ₖ KField.one = a := by
  rw [KField.mul_comm, KField.one_mul]

theorem kright_distrib (a b c : K) : (a +ₖ b) *ₖ c = (a *ₖ c) +ₖ (b *ₖ c) := by
  rw [KField.mul_comm, KField.left_distrib, KField.mul_comm c a, KField.mul_comm c b]

theorem kadd_left_cancel {a b c : K} (h : a +ₖ b = a +ₖ c) : b = c := by
  have h1 : (⊝a) +ₖ (a +ₖ b) = (⊝a) +ₖ (a +ₖ c) := congrArg (KField.add (⊝a)) h
  rw [← KField.add_assoc, ← KField.add_assoc, KField.add_left_neg,
      KField.zero_add, KField.zero_add] at h1
  exact h1

theorem kadd_right_cancel {a b c : K} (h : a +ₖ c = b +ₖ c) : a = b := by
  rw [KField.add_comm a c, KField.add_comm b c] at h
  exact kadd_left_cancel h

theorem ksub_self (a : K) : a -ₖ a = KField.zero := kadd_right_neg a

theorem ksub_eq_zero_iff (a b : K) : a -ₖ b = KField.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : (a -ₖ b) +ₖ b = KField.zero +ₖ b := congrArg (fun x => x +ₖ b) h
    rw [KField.add_assoc, KField.add_left_neg, kadd_zero, KField.zero_add] at h1
    exact h1
  · intro h; subst h; exact ksub_self a

theorem kmul_zero (a : K) : a *ₖ KField.zero = KField.zero := by
  have h : (a *ₖ KField.zero) +ₖ (a *ₖ KField.zero) = (a *ₖ KField.zero) +ₖ KField.zero := by
    rw [← KField.left_distrib, KField.zero_add, kadd_zero]
  exact kadd_left_cancel h

theorem kzero_mul (a : K) : KField.zero *ₖ a = KField.zero := by
  rw [KField.mul_comm, kmul_zero]

theorem kneg_zero : (⊝(KField.zero : K)) = KField.zero := by
  have h : (⊝(KField.zero : K)) +ₖ KField.zero = KField.zero +ₖ KField.zero := by
    rw [KField.add_left_neg, KField.zero_add]
  exact kadd_right_cancel h

theorem kneg_neg (a : K) : ⊝(⊝a) = a := by
  have h : (⊝a) +ₖ (⊝(⊝a)) = (⊝a) +ₖ a := by
    rw [kadd_right_neg, KField.add_left_neg]
  exact kadd_left_cancel h

theorem kneg_add (a b : K) : ⊝(a +ₖ b) = (⊝a) +ₖ (⊝b) := by
  have h : (a +ₖ b) +ₖ (⊝(a +ₖ b)) = (a +ₖ b) +ₖ ((⊝a) +ₖ (⊝b)) := by
    rw [kadd_right_neg]
    calc (KField.zero : K) = (a +ₖ (⊝a)) +ₖ (b +ₖ (⊝b)) := by
            rw [kadd_right_neg, kadd_right_neg, KField.zero_add]
      _ = a +ₖ ((⊝a) +ₖ (b +ₖ (⊝b))) := KField.add_assoc _ _ _
      _ = a +ₖ (b +ₖ ((⊝a) +ₖ (⊝b))) := by
            rw [← KField.add_assoc (⊝a) b (⊝b), KField.add_comm (⊝a) b, KField.add_assoc]
      _ = (a +ₖ b) +ₖ ((⊝a) +ₖ (⊝b)) := (KField.add_assoc _ _ _).symm
  exact kadd_left_cancel h

theorem kmul_neg (a b : K) : a *ₖ (⊝b) = ⊝(a *ₖ b) := by
  have h : (a *ₖ b) +ₖ (a *ₖ (⊝b)) = (a *ₖ b) +ₖ (⊝(a *ₖ b)) := by
    rw [← KField.left_distrib, kadd_right_neg, kmul_zero, kadd_right_neg]
  exact kadd_left_cancel h

theorem kneg_mul (a b : K) : (⊝a) *ₖ b = ⊝(a *ₖ b) := by
  rw [KField.mul_comm, kmul_neg, KField.mul_comm]

theorem kneg_mul_neg (a b : K) : (⊝a) *ₖ (⊝b) = a *ₖ b := by
  rw [kneg_mul, kmul_neg, kneg_neg]

theorem kinv_mul_cancel {a : K} (h : a ≠ KField.zero) : KField.inv a *ₖ a = KField.one := by
  rw [KField.mul_comm, KField.mul_inv_cancel a h]

theorem kmul_eq_zero {a b : K} (h : a *ₖ b = KField.zero) : a = KField.zero ∨ b = KField.zero := by
  by_cases ha : a = KField.zero
  · exact Or.inl ha
  · right
    have h1 : KField.inv a *ₖ (a *ₖ b) = KField.inv a *ₖ KField.zero :=
      congrArg (KField.mul (KField.inv a)) h
    rw [← KField.mul_assoc, kinv_mul_cancel ha, KField.one_mul, kmul_zero] at h1
    exact h1

theorem kinv_ne_zero {a : K} (h : a ≠ KField.zero) : KField.inv a ≠ KField.zero := by
  intro hi
  have h1 := KField.mul_inv_cancel a h
  rw [hi, kmul_zero] at h1
  exact KField.zero_ne_one h1

theorem ksub_add_cancel (a b : K) : (a -ₖ b) +ₖ b = a := by
  rw [KField.add_assoc, KField.add_left_neg, kadd_zero]

theorem kadd_sub_cancel (a b : K) : (a +ₖ b) -ₖ b = a := by
  rw [KField.add_assoc, kadd_right_neg, kadd_zero]

theorem kneg_sub (a b : K) : ⊝(a -ₖ b) = b -ₖ a := by
  rw [kneg_add, kneg_neg, KField.add_comm]

theorem kmul_sub (a b c : K) : a *ₖ (b -ₖ c) = (a *ₖ b) -ₖ (a *ₖ c) := by
  rw [KField.left_distrib, kmul_neg]

theorem ksub_mul (a b c : K) : (a -ₖ b) *ₖ c = (a *ₖ c) -ₖ (b *ₖ c) := by
  rw [kright_distrib, kneg_mul]

theorem kneg_eq_zero_iff (a : K) : (⊝a) = KField.zero ↔ a = KField.zero := by
  constructor
  · intro h; rw [← kneg_neg a, h, kneg_zero]
  · intro h; rw [h, kneg_zero]

theorem ktwo_cancel (htwo : (KField.one : K) +ₖ KField.one ≠ KField.zero) {a : K}
    (h : a +ₖ a = KField.zero) : a = KField.zero := by
  have h1 : (KField.one +ₖ KField.one) *ₖ a = KField.zero := by
    rw [kright_distrib, KField.one_mul]; exact h
  cases kmul_eq_zero h1 with
  | inl h2 => exact absurd h2 htwo
  | inr ha => exact ha

/-! ### Finite sums over `Fin n` -/

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => KField.zero
  | n + 1, f => finSum n (fun i => f i.castSucc) +ₖ f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (KField.zero : K)) = KField.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, kadd_zero]

theorem finSum_one (f : Fin 1 → K) : finSum 1 f = f ⟨0, Nat.zero_lt_one⟩ := by
  simp only [finSum, KField.zero_add]; rfl

theorem finSum_eq_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i = KField.zero) :
    finSum n f = KField.zero := by
  rw [finSum_congr h, finSum_zero]

theorem finSum_add (n : Nat) (f g : Fin n → K) :
    finSum n (fun i => f i +ₖ g i) = finSum n f +ₖ finSum n g := by
  induction n with
  | zero => simp only [finSum, KField.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    calc (finSum n (fun i => f i.castSucc) +ₖ finSum n (fun i => g i.castSucc)) +ₖ
          (f (Fin.last n) +ₖ g (Fin.last n))
      = finSum n (fun i => f i.castSucc) +ₖ
          (finSum n (fun i => g i.castSucc) +ₖ (f (Fin.last n) +ₖ g (Fin.last n))) :=
          KField.add_assoc _ _ _
      _ = finSum n (fun i => f i.castSucc) +ₖ
          (f (Fin.last n) +ₖ (finSum n (fun i => g i.castSucc) +ₖ g (Fin.last n))) := by
          rw [← KField.add_assoc (finSum n _) (f (Fin.last n)),
              KField.add_comm (finSum n _) (f (Fin.last n)), KField.add_assoc]
      _ = (finSum n (fun i => f i.castSucc) +ₖ f (Fin.last n)) +ₖ
          (finSum n (fun i => g i.castSucc) +ₖ g (Fin.last n)) :=
          (KField.add_assoc _ _ _).symm

theorem finSum_neg (n : Nat) (f : Fin n → K) :
    finSum n (fun i => ⊝(f i)) = ⊝(finSum n f) := by
  induction n with
  | zero => simp only [finSum, kneg_zero]
  | succ n ih => simp only [finSum, ih, kneg_add]

theorem finSum_sub (n : Nat) (f g : Fin n → K) :
    finSum n (fun i => f i -ₖ g i) = finSum n f -ₖ finSum n g := by
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left (n : Nat) (c : K) (f : Fin n → K) :
    finSum n (fun i => c *ₖ f i) = c *ₖ finSum n f := by
  induction n with
  | zero => simp only [finSum, kmul_zero]
  | succ n ih => simp only [finSum, ih]; exact (KField.left_distrib _ _ _).symm

theorem finSum_mul_right (n : Nat) (f : Fin n → K) (c : K) :
    finSum n (fun i => f i *ₖ c) = finSum n f *ₖ c := by
  induction n with
  | zero => simp only [finSum, kzero_mul]
  | succ n ih => simp only [finSum, ih, kright_distrib]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih, finSum_add]

theorem finSum_single {n : Nat} (j : Fin n) (c : K) :
    finSum n (fun i => if i = j then c else KField.zero) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hj : j.val < n
    · let j' : Fin n := ⟨j.val, hj⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have hne : Fin.last n ≠ j := by
        intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
      simp only [hne, ↓reduceIte, kadd_zero]
      have hcongr : finSum n (fun i => if i.castSucc = j then c else KField.zero) =
          finSum n (fun i => if i = j' then c else KField.zero) := by
        apply finSum_congr; intro i
        have : (i.castSucc = j) ↔ (i = j') := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          · intro h; rw [h, hcast]
        by_cases hi : i = j'
        · rw [hi]; simp [hcast]
        · simp [show i.castSucc ≠ j from fun h => hi (this.mp h), hi]
      rw [hcongr, ih j']
    · have hlast : Fin.last n = j := Fin.ext (by simp [Fin.last]; omega)
      simp only [hlast, ↓reduceIte]
      have hzero : finSum n (fun i => if i.castSucc = j then c else KField.zero) = KField.zero := by
        calc finSum n (fun i => if i.castSucc = j then c else KField.zero)
            = finSum n (fun _ => (KField.zero : K)) := by
                apply finSum_congr; intro i
                have hne : i.castSucc ≠ j := by
                  intro h; have := congrArg Fin.val h; simp at this; omega
                simp [hne]
          _ = KField.zero := finSum_zero n
      rw [hzero, KField.zero_add]

theorem finSum_single_symm {n : Nat} (j : Fin n) (c : K) :
    finSum n (fun i => if j = i then c else KField.zero) = c := by
  have h : finSum n (fun i => if j = i then c else KField.zero) =
      finSum n (fun i => if i = j then c else KField.zero) := by
    apply finSum_congr; intro i
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, show j ≠ i from fun h => hij h.symm]
  rw [h, finSum_single]

def revFin {n : Nat} (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by omega⟩

theorem revFin_revFin {n : Nat} (i : Fin n) : revFin (revFin i) = i := by
  apply Fin.ext; simp [revFin]; omega

theorem finSum_succ_first (n : Nat) (f : Fin (n + 1) → K) :
    finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ +ₖ finSum n (fun i => f i.succ) := by
  induction n with
  | zero =>
    simp only [finSum, KField.zero_add, kadd_zero]
    rfl
  | succ n ih =>
    change finSum (n + 1) (fun i => f i.castSucc) +ₖ f (Fin.last (n + 1)) =
      f ⟨0, Nat.zero_lt_succ (n + 1)⟩ +ₖ
        (finSum n (fun i => f i.succ.castSucc) +ₖ f (Fin.last n).succ)
    rw [ih (fun i => f i.castSucc), KField.add_assoc]
    rfl

theorem finSum_rev (n : Nat) (f : Fin n → K) :
    finSum n (fun i => f (revFin i)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_first]
    simp only [finSum]
    have h0 : revFin (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = Fin.last n := by
      apply Fin.ext; simp [revFin, Fin.last]
    rw [h0, KField.add_comm]
    congr 1
    have htail : finSum n (fun i => f (revFin i.succ)) =
        finSum n (fun i => f (revFin i).castSucc) := by
      apply finSum_congr; intro i
      congr 1; apply Fin.ext; simp [revFin, Fin.succ, Fin.castSucc]; omega
    rw [htail, ih (fun i => f i.castSucc)]

end FieldLemmas

/-! ## Section 2: Vector Spaces, Bi-Poisson Pencils, and Automorphism Groups -/

class KVecSpace (K : Type) [KField K] (V : Type) where
  vzero : V
  vadd : V → V → V
  vsmul : K → V → V
  vadd_assoc : ∀ u v w : V, vadd (vadd u v) w = vadd u (vadd v w)
  vadd_comm : ∀ u v : V, vadd u v = vadd v u
  vzero_add : ∀ u : V, vadd vzero u = u
  one_vsmul : ∀ u : V, vsmul KField.one u = u
  vsmul_assoc : ∀ (a b : K) (u : V), vsmul a (vsmul b u) = vsmul (a *ₖ b) u
  vsmul_add : ∀ (a : K) (u v : V), vsmul a (vadd u v) = vadd (vsmul a u) (vsmul a v)
  add_vsmul : ∀ (a b : K) (u : V), vsmul (a +ₖ b) u = vadd (vsmul a u) (vsmul b u)
  zero_vsmul : ∀ u : V, vsmul KField.zero u = vzero

section VecSpaceBasics
variable {K : Type} [KField K] {V : Type} [KVecSpace K V]

def vneg (K : Type) [KField K] {V : Type} [KVecSpace K V] (u : V) : V :=
  KVecSpace.vsmul (⊝(KField.one : K)) u

def vsub (K : Type) [KField K] {V : Type} [KVecSpace K V] (u v : V) : V :=
  KVecSpace.vadd (K := K) u (vneg K v)

theorem vadd_zero (u : V) : KVecSpace.vadd (K := K) u (KVecSpace.vzero (K := K)) = u := by
  rw [KVecSpace.vadd_comm, KVecSpace.vzero_add]

theorem vadd_right_neg (u : V) :
    KVecSpace.vadd (K := K) u (vneg K u) = KVecSpace.vzero (K := K) := by
  unfold vneg
  calc KVecSpace.vadd (K := K) u (KVecSpace.vsmul (⊝(KField.one : K)) u)
      = KVecSpace.vadd (K := K) (KVecSpace.vsmul KField.one u)
          (KVecSpace.vsmul (⊝(KField.one : K)) u) := by
          rw [KVecSpace.one_vsmul]
    _ = KVecSpace.vsmul ((KField.one : K) +ₖ (⊝KField.one)) u :=
          (KVecSpace.add_vsmul _ _ _).symm
    _ = KVecSpace.vsmul (KField.zero : K) u := by rw [kadd_right_neg]
    _ = KVecSpace.vzero (K := K) := KVecSpace.zero_vsmul u

theorem vsmul_zero (a : K) :
    KVecSpace.vsmul a (KVecSpace.vzero (K := K) (V := V)) = KVecSpace.vzero (K := K) := by
  rw [← KVecSpace.zero_vsmul (K := K) (KVecSpace.vzero (K := K) (V := V)),
      KVecSpace.vsmul_assoc, kmul_zero, KVecSpace.zero_vsmul]

structure BiPoissonPencil (K : Type) [KField K] (V : Type) [KVecSpace K V] where
  A : V → V → K
  B : V → V → K
  A_add_left : ∀ u v w, A (KVecSpace.vadd (K := K) u v) w = A u w +ₖ A v w
  A_smul_left : ∀ c u v, A (KVecSpace.vsmul c u) v = c *ₖ A u v
  A_skew : ∀ u v, A u v = ⊝(A v u)
  B_add_left : ∀ u v w, B (KVecSpace.vadd (K := K) u v) w = B u w +ₖ B v w
  B_smul_left : ∀ c u v, B (KVecSpace.vsmul c u) v = c *ₖ B u v
  B_skew : ∀ u v, B u v = ⊝(B v u)

theorem BiPoissonPencil.A_add_right (P : BiPoissonPencil K V) (u v w : V) :
    P.A u (KVecSpace.vadd (K := K) v w) = P.A u v +ₖ P.A u w := by
  rw [P.A_skew u, P.A_add_left, kneg_add, ← P.A_skew u v, ← P.A_skew u w]

theorem BiPoissonPencil.A_smul_right (P : BiPoissonPencil K V) (c : K) (u v : V) :
    P.A u (KVecSpace.vsmul c v) = c *ₖ P.A u v := by
  rw [P.A_skew u, P.A_smul_left, ← kmul_neg, ← P.A_skew u v]

theorem BiPoissonPencil.B_add_right (P : BiPoissonPencil K V) (u v w : V) :
    P.B u (KVecSpace.vadd (K := K) v w) = P.B u v +ₖ P.B u w := by
  rw [P.B_skew u, P.B_add_left, kneg_add, ← P.B_skew u v, ← P.B_skew u w]

theorem BiPoissonPencil.B_smul_right (P : BiPoissonPencil K V) (c : K) (u v : V) :
    P.B u (KVecSpace.vsmul c v) = c *ₖ P.B u v := by
  rw [P.B_skew u, P.B_smul_left, ← kmul_neg, ← P.B_skew u v]

theorem BiPoissonPencil.A_zero_left (P : BiPoissonPencil K V) (v : V) :
    P.A (KVecSpace.vzero (K := K)) v = KField.zero := by
  have h := P.A_smul_left KField.zero (KVecSpace.vzero (K := K)) v
  rw [KVecSpace.zero_vsmul, kzero_mul] at h; exact h

theorem BiPoissonPencil.A_zero_right (P : BiPoissonPencil K V) (u : V) :
    P.A u (KVecSpace.vzero (K := K)) = KField.zero := by
  rw [P.A_skew, P.A_zero_left, kneg_zero]

theorem BiPoissonPencil.B_zero_left (P : BiPoissonPencil K V) (v : V) :
    P.B (KVecSpace.vzero (K := K)) v = KField.zero := by
  have h := P.B_smul_left KField.zero (KVecSpace.vzero (K := K)) v
  rw [KVecSpace.zero_vsmul, kzero_mul] at h; exact h

theorem BiPoissonPencil.B_zero_right (P : BiPoissonPencil K V) (u : V) :
    P.B u (KVecSpace.vzero (K := K)) = KField.zero := by
  rw [P.B_skew, P.B_zero_left, kneg_zero]

/-- The automorphism group `Aut(V, J)` of a bi-Poisson pencil `J = {A + λ B}`. -/
structure AutPencil (P : BiPoissonPencil K V) where
  toFun : V → V
  invFun : V → V
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_add : ∀ u v, toFun (KVecSpace.vadd (K := K) u v) = KVecSpace.vadd (K := K) (toFun u) (toFun v)
  map_smul : ∀ (c : K) (u : V), toFun (KVecSpace.vsmul c u) = KVecSpace.vsmul c (toFun u)
  preserves_A : ∀ u v, P.A (toFun u) (toFun v) = P.A u v
  preserves_B : ∀ u v, P.B (toFun u) (toFun v) = P.B u v

theorem AutPencil.map_zero {P : BiPoissonPencil K V} (φ : AutPencil P) :
    φ.toFun (KVecSpace.vzero (K := K)) = KVecSpace.vzero (K := K) := by
  have h := φ.map_smul KField.zero (KVecSpace.vzero (K := K))
  rw [KVecSpace.zero_vsmul, KVecSpace.zero_vsmul] at h; exact h

theorem AutPencil.preserves_pencil {P : BiPoissonPencil K V} (φ : AutPencil P) (lam : K) (u v : V) :
    P.A (φ.toFun u) (φ.toFun v) +ₖ (lam *ₖ P.B (φ.toFun u) (φ.toFun v)) =
    P.A u v +ₖ (lam *ₖ P.B u v) := by
  rw [φ.preserves_A, φ.preserves_B]

def AutPencil.id (P : BiPoissonPencil K V) : AutPencil P where
  toFun := fun v => v
  invFun := fun v => v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  preserves_A := fun _ _ => rfl
  preserves_B := fun _ _ => rfl

def AutPencil.comp {P : BiPoissonPencil K V} (φ ψ : AutPencil P) : AutPencil P where
  toFun := fun v => φ.toFun (ψ.toFun v)
  invFun := fun v => ψ.invFun (φ.invFun v)
  left_inv := fun v => by rw [φ.left_inv, ψ.left_inv]
  right_inv := fun v => by rw [ψ.right_inv, φ.right_inv]
  map_add := fun u v => by rw [ψ.map_add, φ.map_add]
  map_smul := fun c u => by rw [ψ.map_smul, φ.map_smul]
  preserves_A := fun u v => by rw [φ.preserves_A, ψ.preserves_A]
  preserves_B := fun u v => by rw [φ.preserves_B, ψ.preserves_B]

def AutPencil.symm {P : BiPoissonPencil K V} (φ : AutPencil P) : AutPencil P where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_add := fun u v => by
    have h := φ.map_add (φ.invFun u) (φ.invFun v)
    rw [φ.right_inv, φ.right_inv] at h
    calc φ.invFun (KVecSpace.vadd (K := K) u v)
        = φ.invFun (φ.toFun (KVecSpace.vadd (K := K) (φ.invFun u) (φ.invFun v))) := by rw [h]
      _ = KVecSpace.vadd (K := K) (φ.invFun u) (φ.invFun v) := φ.left_inv _
  map_smul := fun c u => by
    have h := φ.map_smul c (φ.invFun u)
    rw [φ.right_inv] at h
    calc φ.invFun (KVecSpace.vsmul c u)
        = φ.invFun (φ.toFun (KVecSpace.vsmul c (φ.invFun u))) := by rw [h]
      _ = KVecSpace.vsmul c (φ.invFun u) := φ.left_inv _
  preserves_A := fun u v => by
    have h := φ.preserves_A (φ.invFun u) (φ.invFun v)
    rw [φ.right_inv, φ.right_inv] at h; exact h.symm
  preserves_B := fun u v => by
    have h := φ.preserves_B (φ.invFun u) (φ.invFun v)
    rw [φ.right_inv, φ.right_inv] at h; exact h.symm

/-- Two vectors lie in the same `Aut(V, J)`-orbit. -/
def InSameOrbit (P : BiPoissonPencil K V) (u v : V) : Prop :=
  ∃ φ : AutPencil P, φ.toFun u = v

theorem InSameOrbit.refl (P : BiPoissonPencil K V) (u : V) : InSameOrbit P u u :=
  ⟨AutPencil.id P, rfl⟩

theorem InSameOrbit.symm {P : BiPoissonPencil K V} {u v : V} (h : InSameOrbit P u v) :
    InSameOrbit P v u := by
  rcases h with ⟨φ, rfl⟩
  exact ⟨φ.symm, φ.left_inv u⟩

theorem InSameOrbit.trans {P : BiPoissonPencil K V} {u v w : V}
    (h1 : InSameOrbit P u v) (h2 : InSameOrbit P v w) : InSameOrbit P u w := by
  rcases h1 with ⟨φ, rfl⟩
  rcases h2 with ⟨ψ, rfl⟩
  exact ⟨ψ.comp φ, rfl⟩

/-- Linear subspace predicate on `V`. -/
structure IsSubspace (K : Type) [KField K] (V : Type) [KVecSpace K V] (U : V → Prop) : Prop where
  zero_mem : U (KVecSpace.vzero (K := K))
  add_mem : ∀ u v, U u → U v → U (KVecSpace.vadd (K := K) u v)
  smul_mem : ∀ (c : K) (u : V), U u → U (KVecSpace.vsmul c u)

/-- A subspace `U ⊆ V` is `Aut(V, J)`-invariant (a fixed point of `Aut(V, J)` on the Grassmannian). -/
def IsAutInvariant (P : BiPoissonPencil K V) (U : V → Prop) : Prop :=
  IsSubspace K V U ∧ ∀ (φ : AutPencil P) (u : V), U u → U (φ.toFun u)

end VecSpaceBasics

/-! ## Section 3: Uniform Kronecker Bi-Poisson Spaces `K(k)^⊕m` -/

namespace Kronecker

/-- Vector space of `m` copies of the `(2k+1)`-dimensional Kronecker block `K(k)`:
    `u.1 : Fin m → Fin k → K` is the `P`-component,
    `u.2 : Fin m → Fin (k + 1) → K` is the `Q`-component (the Kronecker core). -/
abbrev KVec (K : Type) (m k : Nat) : Type :=
  (Fin m → Fin k → K) × (Fin m → Fin (k + 1) → K)

section KroneckerSpace
variable {K : Type} [KField K] {m k : Nat}

def kvzero : KVec K m k :=
  (fun _ _ => KField.zero, fun _ _ => KField.zero)

def kvadd (u v : KVec K m k) : KVec K m k :=
  (fun a i => u.1 a i +ₖ v.1 a i, fun a j => u.2 a j +ₖ v.2 a j)

def kvsmul (c : K) (u : KVec K m k) : KVec K m k :=
  (fun a i => c *ₖ u.1 a i, fun a j => c *ₖ u.2 a j)

instance instKVecSpace : KVecSpace K (KVec K m k) where
  vzero := kvzero
  vadd := kvadd
  vsmul := kvsmul
  vadd_assoc := fun u v w => by
    apply Prod.ext <;> (funext a i; exact KField.add_assoc _ _ _)
  vadd_comm := fun u v => by
    apply Prod.ext <;> (funext a i; exact KField.add_comm _ _)
  vzero_add := fun u => by
    apply Prod.ext <;> (funext a i; exact KField.zero_add _)
  one_vsmul := fun u => by
    apply Prod.ext <;> (funext a i; exact KField.one_mul _)
  vsmul_assoc := fun c d u => by
    apply Prod.ext <;> (funext a i; exact (KField.mul_assoc _ _ _).symm)
  vsmul_add := fun c u v => by
    apply Prod.ext <;> (funext a i; exact KField.left_distrib _ _ _)
  add_vsmul := fun c d u => by
    apply Prod.ext <;> (funext a i; exact kright_distrib _ _ _)
  zero_vsmul := fun u => by
    apply Prod.ext <;> (funext a i; exact kzero_mul _)

/-- Canonical skew-symmetric form `A` on `K(k)^⊕m`: `A(p_{a,i}, q_{a,i}) = 1`. -/
def formA (u v : KVec K m k) : K :=
  finSum m (fun a => finSum k (fun i =>
    (u.1 a i *ₖ v.2 a i.castSucc) -ₖ (u.2 a i.castSucc *ₖ v.1 a i)))

/-- Canonical skew-symmetric form `B` on `K(k)^⊕m`: `B(p_{a,i}, q_{a,i+1}) = 1`. -/
def formB (u v : KVec K m k) : K :=
  finSum m (fun a => finSum k (fun i =>
    (u.1 a i *ₖ v.2 a i.succ) -ₖ (u.2 a i.succ *ₖ v.1 a i)))

theorem formA_add_left (u v w : KVec K m k) :
    formA (kvadd u v) w = formA u w +ₖ formA v w := by
  unfold formA kvadd
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [kright_distrib, kright_distrib, kneg_add]
  -- (x1 + x2) + (-y1 + -y2) = (x1 - y1) + (x2 - y2)
  calc ((u.1 a i *ₖ w.2 a i.castSucc +ₖ v.1 a i *ₖ w.2 a i.castSucc) +ₖ
        (⊝(u.2 a i.castSucc *ₖ w.1 a i) +ₖ ⊝(v.2 a i.castSucc *ₖ w.1 a i)))
      = (u.1 a i *ₖ w.2 a i.castSucc) +ₖ
        ((v.1 a i *ₖ w.2 a i.castSucc) +ₖ
        (⊝(u.2 a i.castSucc *ₖ w.1 a i) +ₖ ⊝(v.2 a i.castSucc *ₖ w.1 a i))) :=
        KField.add_assoc _ _ _
    _ = (u.1 a i *ₖ w.2 a i.castSucc) +ₖ
        (⊝(u.2 a i.castSucc *ₖ w.1 a i) +ₖ
        ((v.1 a i *ₖ w.2 a i.castSucc) +ₖ ⊝(v.2 a i.castSucc *ₖ w.1 a i))) := by
        rw [← KField.add_assoc (v.1 a i *ₖ w.2 a i.castSucc) (⊝(u.2 a i.castSucc *ₖ w.1 a i)),
            KField.add_comm (v.1 a i *ₖ w.2 a i.castSucc) (⊝(u.2 a i.castSucc *ₖ w.1 a i)),
            KField.add_assoc]
    _ = ((u.1 a i *ₖ w.2 a i.castSucc) -ₖ (u.2 a i.castSucc *ₖ w.1 a i)) +ₖ
        ((v.1 a i *ₖ w.2 a i.castSucc) -ₖ (v.2 a i.castSucc *ₖ w.1 a i)) :=
        (KField.add_assoc _ _ _).symm

theorem formB_add_left (u v w : KVec K m k) :
    formB (kvadd u v) w = formB u w +ₖ formB v w := by
  unfold formB kvadd
  rw [← finSum_add]
  apply finSum_congr; intro a
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [kright_distrib, kright_distrib, kneg_add]
  calc ((u.1 a i *ₖ w.2 a i.succ +ₖ v.1 a i *ₖ w.2 a i.succ) +ₖ
        (⊝(u.2 a i.succ *ₖ w.1 a i) +ₖ ⊝(v.2 a i.succ *ₖ w.1 a i)))
      = (u.1 a i *ₖ w.2 a i.succ) +ₖ
        ((v.1 a i *ₖ w.2 a i.succ) +ₖ
        (⊝(u.2 a i.succ *ₖ w.1 a i) +ₖ ⊝(v.2 a i.succ *ₖ w.1 a i))) :=
        KField.add_assoc _ _ _
    _ = (u.1 a i *ₖ w.2 a i.succ) +ₖ
        (⊝(u.2 a i.succ *ₖ w.1 a i) +ₖ
        ((v.1 a i *ₖ w.2 a i.succ) +ₖ ⊝(v.2 a i.succ *ₖ w.1 a i))) := by
        rw [← KField.add_assoc (v.1 a i *ₖ w.2 a i.succ) (⊝(u.2 a i.succ *ₖ w.1 a i)),
            KField.add_comm (v.1 a i *ₖ w.2 a i.succ) (⊝(u.2 a i.succ *ₖ w.1 a i)),
            KField.add_assoc]
    _ = ((u.1 a i *ₖ w.2 a i.succ) -ₖ (u.2 a i.succ *ₖ w.1 a i)) +ₖ
        ((v.1 a i *ₖ w.2 a i.succ) -ₖ (v.2 a i.succ *ₖ w.1 a i)) :=
        (KField.add_assoc _ _ _).symm

theorem formA_smul_left (c : K) (u v : KVec K m k) :
    formA (kvsmul c u) v = c *ₖ formA u v := by
  unfold formA kvsmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [kmul_sub, KField.mul_assoc, KField.mul_assoc]

theorem formB_smul_left (c : K) (u v : KVec K m k) :
    formB (kvsmul c u) v = c *ₖ formB u v := by
  unfold formB kvsmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro a
  rw [← finSum_mul_left]
  apply finSum_congr; intro i
  rw [kmul_sub, KField.mul_assoc, KField.mul_assoc]

theorem formA_skew (u v : KVec K m k) : formA u v = ⊝(formA v u) := by
  unfold formA
  rw [← finSum_neg]
  apply finSum_congr; intro a
  rw [← finSum_neg]
  apply finSum_congr; intro i
  rw [kneg_sub, KField.mul_comm (v.2 a i.castSucc), KField.mul_comm (v.1 a i)]

theorem formB_skew (u v : KVec K m k) : formB u v = ⊝(formB v u) := by
  unfold formB
  rw [← finSum_neg]
  apply finSum_congr; intro a
  rw [← finSum_neg]
  apply finSum_congr; intro i
  rw [kneg_sub, KField.mul_comm (v.2 a i.succ), KField.mul_comm (v.1 a i)]

/-- The canonical uniform Kronecker bi-Poisson pencil `K(k)^⊕m`. -/
def kroneckerPencil (K : Type) [KField K] (m k : Nat) : BiPoissonPencil K (KVec K m k) where
  A := formA
  B := formB
  A_add_left := formA_add_left
  A_smul_left := formA_smul_left
  A_skew := formA_skew
  B_add_left := formB_add_left
  B_smul_left := formB_smul_left
  B_skew := formB_skew

/-! ### Basis vectors and coordinate extraction -/

def ep (a : Fin m) (i : Fin k) : KVec K m k :=
  (fun b l => if b = a ∧ l = i then KField.one else KField.zero, fun _ _ => KField.zero)

def eq (a : Fin m) (j : Fin (k + 1)) : KVec K m k :=
  (fun _ _ => KField.zero, fun b l => if b = a ∧ l = j then KField.one else KField.zero)

theorem formA_ep (a : Fin m) (i : Fin k) (v : KVec K m k) :
    formA (ep a i) v = v.2 a i.castSucc := by
  unfold formA ep
  have h1 : ∀ b, finSum k (fun l =>
      ((if b = a ∧ l = i then KField.one else KField.zero) *ₖ v.2 b l.castSucc) -ₖ
      (KField.zero *ₖ v.1 b l)) =
      if b = a then v.2 a i.castSucc else KField.zero := by
    intro b
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      have h2 : finSum k (fun l =>
          ((if True ∧ l = i then KField.one else KField.zero) *ₖ v.2 b l.castSucc) -ₖ
          (KField.zero *ₖ v.1 b l)) =
          finSum k (fun l => if l = i then v.2 b i.castSucc else KField.zero) := by
        apply finSum_congr; intro l
        by_cases hli : l = i
        · subst hli; simp [KField.one_mul, kzero_mul, kneg_zero, kadd_zero]
        · simp [hli, kzero_mul, kneg_zero, kadd_zero]
      rw [h2, finSum_single]
    · simp only [hba, ↓reduceIte]
      apply finSum_eq_zero; intro l
      simp [hba, kzero_mul, kneg_zero, kadd_zero]
  have h3 := finSum_congr h1
  rw [h3, finSum_single]

theorem formB_ep (a : Fin m) (i : Fin k) (v : KVec K m k) :
    formB (ep a i) v = v.2 a i.succ := by
  unfold formB ep
  have h1 : ∀ b, finSum k (fun l =>
      ((if b = a ∧ l = i then KField.one else KField.zero) *ₖ v.2 b l.succ) -ₖ
      (KField.zero *ₖ v.1 b l)) =
      if b = a then v.2 a i.succ else KField.zero := by
    intro b
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      have h2 : finSum k (fun l =>
          ((if True ∧ l = i then KField.one else KField.zero) *ₖ v.2 b l.succ) -ₖ
          (KField.zero *ₖ v.1 b l)) =
          finSum k (fun l => if l = i then v.2 b i.succ else KField.zero) := by
        apply finSum_congr; intro l
        by_cases hli : l = i
        · subst hli; simp [KField.one_mul, kzero_mul, kneg_zero, kadd_zero]
        · simp [hli, kzero_mul, kneg_zero, kadd_zero]
      rw [h2, finSum_single]
    · simp only [hba, ↓reduceIte]
      apply finSum_eq_zero; intro l
      simp [hba, kzero_mul, kneg_zero, kadd_zero]
  have h3 := finSum_congr h1
  rw [h3, finSum_single]

theorem formA_eq_castSucc (v : KVec K m k) (a : Fin m) (i : Fin k) :
    formA v (eq a i.castSucc) = v.1 a i := by
  unfold formA eq
  have h1 : ∀ b, finSum k (fun l =>
      (v.1 b l *ₖ (if b = a ∧ l.castSucc = i.castSucc then KField.one else KField.zero)) -ₖ
      (v.2 b l.castSucc *ₖ KField.zero)) =
      if b = a then v.1 a i else KField.zero := by
    intro b
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      have h2 : finSum k (fun l =>
          (v.1 b l *ₖ (if True ∧ l.castSucc = i.castSucc then KField.one else KField.zero)) -ₖ
          (v.2 b l.castSucc *ₖ KField.zero)) =
          finSum k (fun l => if l = i then v.1 b i else KField.zero) := by
        apply finSum_congr; intro l
        have hiff : l.castSucc = i.castSucc ↔ l = i := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
          · intro h; rw [h]
        by_cases hli : l = i
        · subst hli; simp [kmul_one, kmul_zero, kneg_zero, kadd_zero]
        · simp [show l.castSucc ≠ i.castSucc from fun h => hli (hiff.mp h),
                hli, kmul_zero, kneg_zero, kadd_zero]
      rw [h2, finSum_single]
    · simp only [hba, ↓reduceIte]
      apply finSum_eq_zero; intro l
      simp [hba, kmul_zero, kneg_zero, kadd_zero]
  have h3 := finSum_congr h1
  rw [h3, finSum_single]

theorem formB_eq_succ (v : KVec K m k) (a : Fin m) (i : Fin k) :
    formB v (eq a i.succ) = v.1 a i := by
  unfold formB eq
  have h1 : ∀ b, finSum k (fun l =>
      (v.1 b l *ₖ (if b = a ∧ l.succ = i.succ then KField.one else KField.zero)) -ₖ
      (v.2 b l.succ *ₖ KField.zero)) =
      if b = a then v.1 a i else KField.zero := by
    intro b
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      have h2 : finSum k (fun l =>
          (v.1 b l *ₖ (if True ∧ l.succ = i.succ then KField.one else KField.zero)) -ₖ
          (v.2 b l.succ *ₖ KField.zero)) =
          finSum k (fun l => if l = i then v.1 b i else KField.zero) := by
        apply finSum_congr; intro l
        have hiff : l.succ = i.succ ↔ l = i := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this)
          · intro h; rw [h]
        by_cases hli : l = i
        · subst hli; simp [kmul_one, kmul_zero, kneg_zero, kadd_zero]
        · simp [show l.succ ≠ i.succ from fun h => hli (hiff.mp h),
                hli, kmul_zero, kneg_zero, kadd_zero]
      rw [h2, finSum_single]
    · simp only [hba, ↓reduceIte]
      apply finSum_eq_zero; intro l
      simp [hba, kmul_zero, kneg_zero, kadd_zero]
  have h3 := finSum_congr h1
  rw [h3, finSum_single]

theorem formA_eq_last (v : KVec K m k) (a : Fin m) :
    formA v (eq a (Fin.last k)) = KField.zero := by
  unfold formA eq
  apply finSum_eq_zero; intro b
  apply finSum_eq_zero; intro l
  have hne : l.castSucc ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
  simp [hne, kmul_zero, kneg_zero, kadd_zero]

theorem formB_eq_zero (v : KVec K m k) (a : Fin m) :
    formB v (eq a ⟨0, Nat.zero_lt_succ k⟩) = KField.zero := by
  unfold formB eq
  apply finSum_eq_zero; intro b
  apply finSum_eq_zero; intro l
  have hne : l.succ ≠ ⟨0, Nat.zero_lt_succ k⟩ := by
    intro h; have := congrArg Fin.val h; simp [Fin.succ] at this
  have hfalse : ¬ (b = a ∧ l.succ = ⟨0, Nat.zero_lt_succ k⟩) := fun h => hne h.2
  dsimp only
  simp only [hfalse, ↓reduceIte, kmul_zero, kneg_zero, kadd_zero]

/-- Key shift identity: `B(v, q_{a, i+1}) = A(v, q_{a, i})` for all `v`, `a`, `i`. -/
theorem formB_eq_succ_eq_formA_eq_castSucc (v : KVec K m k) (a : Fin m) (i : Fin k) :
    formB v (eq a i.succ) = formA v (eq a i.castSucc) := by
  rw [formB_eq_succ, formA_eq_castSucc]

/-- Characterization of `ker A`: `u ∈ ker A` iff `u.1 = 0` and `u.2 a i.castSucc = 0`. -/
theorem mem_kerA_iff (u : KVec K m k) :
    (∀ v, formA v u = KField.zero) ↔
    (∀ a i, u.1 a i = KField.zero) ∧ (∀ a (i : Fin k), u.2 a i.castSucc = KField.zero) := by
  constructor
  · intro h
    constructor
    · intro a i
      have h1 := h (eq a i.castSucc)
      rw [formA_skew, formA_eq_castSucc, kneg_eq_zero_iff] at h1
      exact h1
    · intro a i
      have h1 := h (ep a i)
      rw [formA_ep] at h1
      exact h1
  · rintro ⟨h1, h2⟩ v
    unfold formA
    apply finSum_eq_zero; intro a
    apply finSum_eq_zero; intro i
    rw [h2 a i, h1 a i, kmul_zero, kmul_zero, kneg_zero, kadd_zero]

/-- Characterization of `ker B`: `u ∈ ker B` iff `u.1 = 0` and `u.2 a i.succ = 0`. -/
theorem mem_kerB_iff (u : KVec K m k) :
    (∀ v, formB v u = KField.zero) ↔
    (∀ a i, u.1 a i = KField.zero) ∧ (∀ a (i : Fin k), u.2 a i.succ = KField.zero) := by
  constructor
  · intro h
    constructor
    · intro a i
      have h1 := h (eq a i.succ)
      rw [formB_skew, formB_eq_succ, kneg_eq_zero_iff] at h1
      exact h1
    · intro a i
      have h1 := h (ep a i)
      rw [formB_ep] at h1
      exact h1
  · rintro ⟨h1, h2⟩ v
    unfold formB
    apply finSum_eq_zero; intro a
    apply finSum_eq_zero; intro i
    rw [h2 a i, h1 a i, kmul_zero, kmul_zero, kneg_zero, kadd_zero]

/-! ### Exact Structure of `Aut(K(k)^⊕m, J)` via Forward + Backward Induction -/

theorem aut_preserves_kerA (φ : AutPencil (kroneckerPencil K m k)) (u : KVec K m k)
    (hu : ∀ v, formA v u = KField.zero) : ∀ v, formA v (φ.toFun u) = KField.zero := by
  intro v
  have h := φ.preserves_A (φ.invFun v) u
  rw [φ.right_inv] at h
  change formA v (φ.toFun u) = formA (φ.invFun v) u at h
  rw [h, hu]

theorem aut_preserves_kerB (φ : AutPencil (kroneckerPencil K m k)) (u : KVec K m k)
    (hu : ∀ v, formB v u = KField.zero) : ∀ v, formB v (φ.toFun u) = KField.zero := by
  intro v
  have h := φ.preserves_B (φ.invFun v) u
  rw [φ.right_inv] at h
  change formB v (φ.toFun u) = formB (φ.invFun v) u at h
  rw [h, hu]

/-- Helper: linear combination of `eq b j` over `b : Fin m`. -/
def linCombEq (coeffs : Fin m → K) (j : Fin (k + 1)) : KVec K m k :=
  (fun _ _ => KField.zero, fun b l => if l = j then coeffs b else KField.zero)

theorem formA_linCombEq_castSucc (v : KVec K m k) (coeffs : Fin m → K) (i : Fin k) :
    formA v (linCombEq coeffs i.castSucc) = finSum m (fun b => coeffs b *ₖ v.1 b i) := by
  unfold formA linCombEq
  apply finSum_congr; intro b
  have h : finSum k (fun l =>
      (v.1 b l *ₖ (if l.castSucc = i.castSucc then coeffs b else KField.zero)) -ₖ
      (v.2 b l.castSucc *ₖ KField.zero)) =
      finSum k (fun l => if l = i then coeffs b *ₖ v.1 b i else KField.zero) := by
    apply finSum_congr; intro l
    have hiff : l.castSucc = i.castSucc ↔ l = i := by
      constructor
      · intro h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
      · intro h; rw [h]
    by_cases hli : l = i
    · subst hli; simp only [↓reduceIte, kmul_zero, kneg_zero, kadd_zero]; exact KField.mul_comm _ _
    · simp [show l.castSucc ≠ i.castSucc from fun h => hli (hiff.mp h),
            hli, kmul_zero, kneg_zero, kadd_zero]
  rw [h, finSum_single]

theorem formB_linCombEq_succ (v : KVec K m k) (coeffs : Fin m → K) (i : Fin k) :
    formB v (linCombEq coeffs i.succ) = finSum m (fun b => coeffs b *ₖ v.1 b i) := by
  unfold formB linCombEq
  apply finSum_congr; intro b
  have h : finSum k (fun l =>
      (v.1 b l *ₖ (if l.succ = i.succ then coeffs b else KField.zero)) -ₖ
      (v.2 b l.succ *ₖ KField.zero)) =
      finSum k (fun l => if l = i then coeffs b *ₖ v.1 b i else KField.zero) := by
    apply finSum_congr; intro l
    have hiff : l.succ = i.succ ↔ l = i := by
      constructor
      · intro h; exact Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this)
      · intro h; rw [h]
    by_cases hli : l = i
    · subst hli; simp only [↓reduceIte, kmul_zero, kneg_zero, kadd_zero]; exact KField.mul_comm _ _
    · simp [show l.succ ≠ i.succ from fun h => hli (hiff.mp h),
            hli, kmul_zero, kneg_zero, kadd_zero]
  rw [h, finSum_single]

/-- Key Toeplitz identity for `Q`-coordinates of `φ(eq a j)`:
    `(φ(eq a (i+1))).2 b (r+1) = (φ(eq a i)).2 b r`. -/
theorem aut_eq_Q_toeplitz (φ : AutPencil (kroneckerPencil K m k))
    (a b : Fin m) (r i : Fin k) :
    (φ.toFun (eq a i.succ)).2 b r.succ = (φ.toFun (eq a i.castSucc)).2 b r.castSucc := by
  calc (φ.toFun (eq a i.succ)).2 b r.succ
      = formB (ep b r) (φ.toFun (eq a i.succ)) := (formB_ep b r _).symm
    _ = formB (φ.toFun (φ.invFun (ep b r))) (φ.toFun (eq a i.succ)) := by rw [φ.right_inv]
    _ = formB (φ.invFun (ep b r)) (eq a i.succ) := φ.preserves_B _ _
    _ = formA (φ.invFun (ep b r)) (eq a i.castSucc) := formB_eq_succ_eq_formA_eq_castSucc _ a i
    _ = formA (φ.toFun (φ.invFun (ep b r))) (φ.toFun (eq a i.castSucc)) := (φ.preserves_A _ _).symm
    _ = formA (ep b r) (φ.toFun (eq a i.castSucc)) := by rw [φ.right_inv]
    _ = (φ.toFun (eq a i.castSucc)).2 b r.castSucc := formA_ep b r _

/-- Shift-down helper on the Toeplitz matrix `M l j = (φ(eq a j)).2 b l`. -/
theorem aut_eq_Q_shift_down (φ : AutPencil (kroneckerPencil K m k)) (a b : Fin m) :
    ∀ (d : Nat) (l j : Nat) (hl : l + d < k + 1) (hj : j + d < k + 1),
      (φ.toFun (eq a ⟨j + d, hj⟩)).2 b ⟨l + d, hl⟩ =
      (φ.toFun (eq a ⟨j, by omega⟩)).2 b ⟨l, by omega⟩ := by
  intro d
  induction d with
  | zero => intro l j hl hj; rfl
  | succ d ih =>
    intro l j hl hj
    let r : Fin k := ⟨l + d, by omega⟩
    let i : Fin k := ⟨j + d, by omega⟩
    have hr : r.succ = ⟨l + (d + 1), hl⟩ := Fin.ext (by simp [r, Fin.succ]; omega)
    have hi : i.succ = ⟨j + (d + 1), hj⟩ := Fin.ext (by simp [i, Fin.succ]; omega)
    rw [← hr, ← hi, aut_eq_Q_toeplitz φ a b r i]
    exact ih l j (by omega) (by omega)

/-- Exact `Q`-coordinates of `φ(eq a j)`: scalar multiple `C b a` on the diagonal, `0` off-diagonal! -/
theorem aut_eq_Q_diag (φ : AutPencil (kroneckerPencil K m k)) (a b : Fin m)
    (l j : Fin (k + 1)) :
    (φ.toFun (eq a j)).2 b l =
      if l = j then (φ.toFun (eq a ⟨0, Nat.zero_lt_succ k⟩)).2 b ⟨0, Nat.zero_lt_succ k⟩
      else KField.zero := by
  by_cases hlj : l = j
  · subst hlj
    simp only [↓reduceIte]
    have h := aut_eq_Q_shift_down φ a b l.val 0 0 (by omega) (by omega)
    simpa using h
  · simp only [hlj, ↓reduceIte]
    by_cases hlt : j.val < l.val
    · -- Shift down by j.val to (l - j, 0), which is in ker B
      have h := aut_eq_Q_shift_down φ a b j.val (l.val - j.val) 0 (by omega) (by omega)
      have hl' : (⟨l.val - j.val + j.val, by omega⟩ : Fin (k + 1)) = l := Fin.ext (by simp; omega)
      have hj' : (⟨0 + j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by simp)
      rw [hl', hj'] at h
      rw [h]
      have hker := (mem_kerB_iff _).mp (aut_preserves_kerB φ _ (fun v => formB_eq_zero v a))
      let r : Fin k := ⟨l.val - j.val - 1, by omega⟩
      have hr : r.succ = ⟨l.val - j.val, by omega⟩ := Fin.ext (by simp [r, Fin.succ]; omega)
      rw [← hr]; exact hker.2 b r
    · -- l.val < j.val: shift up by (k - j.val) to (l + k - j, k), which is in ker A
      have hgt : l.val < j.val := by
        have hne : l.val ≠ j.val := fun h => hlj (Fin.ext h)
        omega
      have h := aut_eq_Q_shift_down φ a b (k - j.val) l.val j.val (by omega) (by omega)
      have hj' : (⟨j.val + (k - j.val), by omega⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hj'] at h
      rw [← h]
      have hker := (mem_kerA_iff _).mp (aut_preserves_kerA φ _ (fun v => formA_eq_last v a))
      let r : Fin k := ⟨l.val + (k - j.val), by omega⟩
      have hr : r.castSucc = ⟨l.val + (k - j.val), by omega⟩ := Fin.ext rfl
      rw [← hr]; exact hker.2 b r

/-- All `P`-coordinates of `φ(eq a j)` vanish! (Proved by induction on `r : Nat`.) -/
theorem aut_eq_P_zero (φ : AutPencil (kroneckerPencil K m k)) (a b : Fin m) :
    ∀ (r : Nat) (hr : r < k) (j : Fin (k + 1)),
      (φ.toFun (eq a j)).1 b ⟨r, hr⟩ = KField.zero := by
  intro r
  induction r with
  | zero =>
    intro hr j
    by_cases hj : j.val < k
    · let i : Fin k := ⟨j.val, hj⟩
      have hi : i.castSucc = j := Fin.ext rfl
      rw [← hi]
      have h0 : formB (eq b ⟨0, Nat.zero_lt_succ k⟩) (φ.toFun (eq a i.succ)) = KField.zero := by
        rw [formB_skew, formB_eq_zero, kneg_zero]
      have hshift : formA (eq b ⟨0, Nat.zero_lt_succ k⟩) (φ.toFun (eq a i.castSucc)) =
          formB (eq b ⟨0, Nat.zero_lt_succ k⟩) (φ.toFun (eq a i.succ)) := by
        calc formA (eq b ⟨0, Nat.zero_lt_succ k⟩) (φ.toFun (eq a i.castSucc))
            = formA (φ.toFun (φ.invFun (eq b ⟨0, Nat.zero_lt_succ k⟩))) (φ.toFun (eq a i.castSucc)) := by
                rw [φ.right_inv]
          _ = formA (φ.invFun (eq b ⟨0, Nat.zero_lt_succ k⟩)) (eq a i.castSucc) := φ.preserves_A _ _
          _ = formB (φ.invFun (eq b ⟨0, Nat.zero_lt_succ k⟩)) (eq a i.succ) :=
                (formB_eq_succ_eq_formA_eq_castSucc _ a i).symm
          _ = formB (φ.toFun (φ.invFun (eq b ⟨0, Nat.zero_lt_succ k⟩))) (φ.toFun (eq a i.succ)) :=
                (φ.preserves_B _ _).symm
          _ = formB (eq b ⟨0, Nat.zero_lt_succ k⟩) (φ.toFun (eq a i.succ)) := by rw [φ.right_inv]
      rw [h0] at hshift
      have hval : formA (eq b ⟨0, Nat.zero_lt_succ k⟩) (φ.toFun (eq a i.castSucc)) =
          ⊝((φ.toFun (eq a i.castSucc)).1 b ⟨0, hr⟩) := by
        rw [formA_skew]
        have hc : (⟨0, hr⟩ : Fin k).castSucc = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext rfl
        rw [← hc, formA_eq_castSucc]
      rw [hval, kneg_eq_zero_iff] at hshift
      exact hshift
    · have hlast : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast]
      exact ((mem_kerA_iff _).mp (aut_preserves_kerA φ _ (fun v => formA_eq_last v a))).1 b ⟨0, hr⟩
  | succ s ih =>
    intro hr j
    by_cases hj : j.val < k
    · let i : Fin k := ⟨j.val, hj⟩
      have hi : i.castSucc = j := Fin.ext rfl
      rw [← hi]
      let rfin : Fin k := ⟨s + 1, hr⟩
      let sfin : Fin k := ⟨s, by omega⟩
      have hrc : rfin.castSucc = sfin.succ := Fin.ext (by simp [rfin, sfin, Fin.succ])
      have hshift : formA (eq b rfin.castSucc) (φ.toFun (eq a i.castSucc)) =
          formB (eq b rfin.castSucc) (φ.toFun (eq a i.succ)) := by
        calc formA (eq b rfin.castSucc) (φ.toFun (eq a i.castSucc))
            = formA (φ.toFun (φ.invFun (eq b rfin.castSucc))) (φ.toFun (eq a i.castSucc)) := by
                rw [φ.right_inv]
          _ = formA (φ.invFun (eq b rfin.castSucc)) (eq a i.castSucc) := φ.preserves_A _ _
          _ = formB (φ.invFun (eq b rfin.castSucc)) (eq a i.succ) :=
                (formB_eq_succ_eq_formA_eq_castSucc _ a i).symm
          _ = formB (φ.toFun (φ.invFun (eq b rfin.castSucc))) (φ.toFun (eq a i.succ)) :=
                (φ.preserves_B _ _).symm
          _ = formB (eq b rfin.castSucc) (φ.toFun (eq a i.succ)) := by rw [φ.right_inv]
      rw [formA_skew, formA_eq_castSucc, hrc, formB_skew, formB_eq_succ] at hshift
      rw [ih (by omega) i.succ, kneg_zero, kneg_eq_zero_iff] at hshift
      exact hshift
    · have hlast : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast]
      exact ((mem_kerA_iff _).mp (aut_preserves_kerA φ _ (fun v => formA_eq_last v a))).1 b ⟨s + 1, hr⟩

/-- The `m × m` scalar matrix `C(φ)` governing the action of `φ ∈ Aut(K(k)^⊕m)` on `Q`. -/
def autQMat (φ : AutPencil (kroneckerPencil K m k)) (b a : Fin m) : K :=
  (φ.toFun (eq a ⟨0, Nat.zero_lt_succ k⟩)).2 b ⟨0, Nat.zero_lt_succ k⟩

/-- Any linear map on `KVec K m k` preserves finite sums of basis vectors `eq`. -/
theorem aut_map_Q_vector (φ : AutPencil (kroneckerPencil K m k))
    (q : Fin m → Fin (k + 1) → K) :
    φ.toFun (fun _ _ => KField.zero, q) =
      (fun _ _ => KField.zero, fun b j => finSum m (fun a => autQMat φ b a *ₖ q a j)) := by
  -- Decompose (0, q) as ∑_a ∑_j q a j • eq a j
  have hlin : ∀ (n : Nat) (f : Fin n → KVec K m k),
      φ.toFun (fun b i => finSum n (fun t => (f t).1 b i),
               fun b j => finSum n (fun t => (f t).2 b j)) =
      (fun b i => finSum n (fun t => (φ.toFun (f t)).1 b i),
       fun b j => finSum n (fun t => (φ.toFun (f t)).2 b j)) := by
    intro n f
    induction n with
    | zero => exact φ.map_zero
    | succ n ih =>
      have hsplit : (fun b i => finSum (n + 1) (fun t => (f t).1 b i),
                     fun b j => finSum (n + 1) (fun t => (f t).2 b j)) =
          KVecSpace.vadd (K := K) (fun b i => finSum n (fun t => (f t.castSucc).1 b i),
                 fun b j => finSum n (fun t => (f t.castSucc).2 b j)) (f (Fin.last n)) := rfl
      rw [hsplit, φ.map_add, ih (fun t => f t.castSucc)]
      rfl
  have hdecomp : ((fun _ _ => (KField.zero : K), q) : KVec K m k) =
      (fun b i => finSum m (fun a => finSum (k + 1) (fun j => (KVecSpace.vsmul (q a j) (eq a j)).1 b i)),
       fun b l => finSum m (fun a => finSum (k + 1) (fun j => (KVecSpace.vsmul (q a j) (eq a j)).2 b l))) := by
    apply Prod.ext
    · funext b i
      symm; apply finSum_eq_zero; intro a
      apply finSum_eq_zero; intro j
      exact kmul_zero _
    · funext b l
      symm
      have h1 : ∀ a, finSum (k + 1) (fun j => (KVecSpace.vsmul (q a j) (eq a j)).2 b l) =
          if a = b then q b l else KField.zero := by
        intro a
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have h2 : finSum (k + 1) (fun j => (KVecSpace.vsmul (q a j) (eq a j)).2 a l) =
              finSum (k + 1) (fun j => if j = l then q a l else KField.zero) := by
            apply finSum_congr; intro j
            change q a j *ₖ (eq a j).2 a l = _
            unfold eq
            by_cases hjl : j = l
            · subst hjl; simp [kmul_one]
            · simp [show l ≠ j from fun h => hjl h.symm, hjl, kmul_zero]
          rw [h2, finSum_single]
        · simp only [hab, ↓reduceIte]
          apply finSum_eq_zero; intro j
          change q a j *ₖ (eq a j).2 b l = KField.zero
          unfold eq
          simp [show b ≠ a from fun h => hab h.symm, kmul_zero]
      have hc := finSum_congr h1
      dsimp only at hc ⊢
      rw [hc, finSum_single]
  let g_a : Fin m → KVec K m k := fun a =>
    (fun b i => finSum (k + 1) (fun j => (kvsmul (q a j) (eq a j)).1 b i),
     fun b l => finSum (k + 1) (fun j => (kvsmul (q a j) (eq a j)).2 b l))
  have hdecomp2 : ((fun _ _ => (KField.zero : K), q) : KVec K m k) =
      (fun b i => finSum m (fun a => (g_a a).1 b i),
       fun b l => finSum m (fun a => (g_a a).2 b l)) := hdecomp
  rw [hdecomp2, hlin m g_a]
  apply Prod.ext
  · funext b i
    apply finSum_eq_zero; intro a
    dsimp [g_a]
    rw [hlin (k + 1) (fun j => kvsmul (q a j) (eq a j))]
    apply finSum_eq_zero; intro j
    change (φ.toFun (KVecSpace.vsmul (q a j) (eq a j))).1 b i = KField.zero
    rw [φ.map_smul]
    change q a j *ₖ (φ.toFun (eq a j)).1 b i = KField.zero
    rw [aut_eq_P_zero φ a b i.val i.isLt j, kmul_zero]
  · funext b l
    apply finSum_congr; intro a
    dsimp [g_a]
    rw [hlin (k + 1) (fun j => kvsmul (q a j) (eq a j))]
    have h2 : finSum (k + 1) (fun j => (φ.toFun (kvsmul (q a j) (eq a j))).2 b l) =
        finSum (k + 1) (fun j => if j = l then autQMat φ b a *ₖ q a l else KField.zero) := by
      apply finSum_congr; intro j
      change (φ.toFun (KVecSpace.vsmul (q a j) (eq a j))).2 b l = _
      rw [φ.map_smul]
      change q a j *ₖ (φ.toFun (eq a j)).2 b l = _
      rw [aut_eq_Q_diag φ a b l j]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte, autQMat]; exact KField.mul_comm _ _
      · simp [show l ≠ j from fun h => hjl h.symm, hjl, kmul_zero]
    dsimp only
    rw [h2, finSum_single]

/-- Exact action of `φ ∈ Aut(K(k)^⊕m)` on the `P`-component:
    `(φ(p, q)).1 = (C(φ⁻¹)ᵀ • p)`! -/
theorem aut_map_P_component (φ : AutPencil (kroneckerPencil K m k)) (v : KVec K m k)
    (b : Fin m) (i : Fin k) :
    (φ.toFun v).1 b i = finSum m (fun a => autQMat φ.symm a b *ₖ v.1 a i) := by
  calc (φ.toFun v).1 b i
      = formA (φ.toFun v) (eq b i.castSucc) := (formA_eq_castSucc _ b i).symm
    _ = formA (φ.toFun v) (φ.toFun (φ.invFun (eq b i.castSucc))) := by rw [φ.right_inv]
    _ = formA v (φ.invFun (eq b i.castSucc)) := φ.preserves_A _ _
    _ = formA v (φ.symm.toFun (eq b i.castSucc)) := rfl
    _ = formA v (linCombEq (fun a => autQMat φ.symm a b) i.castSucc) := by
          congr 1
          apply Prod.ext
          · funext a r; exact aut_eq_P_zero φ.symm b a r.val r.isLt i.castSucc
          · funext a l; exact aut_eq_Q_diag φ.symm b a l i.castSucc
    _ = finSum m (fun a => autQMat φ.symm a b *ₖ v.1 a i) := formA_linCombEq_castSucc v _ i

/-- `autQMat φ` and `autQMat φ.symm` are mutual `m × m` matrix inverses! -/
theorem autQMat_mul_symm (φ : AutPencil (kroneckerPencil K m k)) (b c : Fin m) :
    finSum m (fun a => autQMat φ b a *ₖ autQMat φ.symm a c) =
      if b = c then KField.one else KField.zero := by
  have h1 := φ.right_inv (eq c ⟨0, Nat.zero_lt_succ k⟩)
  have h2 : φ.symm.toFun (eq c ⟨0, Nat.zero_lt_succ k⟩) =
      (fun _ _ => KField.zero, fun a j => if j = ⟨0, Nat.zero_lt_succ k⟩ then autQMat φ.symm a c else KField.zero) := by
    apply Prod.ext
    · funext a r; exact aut_eq_P_zero φ.symm c a r.val r.isLt _
    · funext a j; exact aut_eq_Q_diag φ.symm c a j _
  change φ.toFun (φ.symm.toFun (eq c ⟨0, Nat.zero_lt_succ k⟩)) = eq c ⟨0, Nat.zero_lt_succ k⟩ at h1
  rw [h2, aut_map_Q_vector] at h1
  have h3 := congrArg (fun v => v.2 b ⟨0, Nat.zero_lt_succ k⟩) h1
  simpa [eq] using h3

theorem autQMat_symm_mul (φ : AutPencil (kroneckerPencil K m k)) (b c : Fin m) :
    finSum m (fun a => autQMat φ.symm b a *ₖ autQMat φ a c) =
      if b = c then KField.one else KField.zero := by
  simpa [AutPencil.symm] using autQMat_mul_symm φ.symm b c

/-! ### Explicit Constructors of `Aut(K(k)^⊕m, J)`: `GL_m(K)` and Symmetric Block-Hankel Shears -/

/-- Diagonal `GL_m(K)` automorphism: `(p, q) ↦ (Cinvᵀ • p, C • q)`. -/
def autDiag (C Cinv : Fin m → Fin m → K)
    (hL : ∀ a c, finSum m (fun b => Cinv a b *ₖ C b c) = if a = c then KField.one else KField.zero)
    (hR : ∀ a c, finSum m (fun b => C a b *ₖ Cinv b c) = if a = c then KField.one else KField.zero) :
    AutPencil (kroneckerPencil K m k) where
  toFun := fun u =>
    (fun b i => finSum m (fun a => Cinv a b *ₖ u.1 a i),
     fun b j => finSum m (fun a => C b a *ₖ u.2 a j))
  invFun := fun u =>
    (fun b i => finSum m (fun a => C a b *ₖ u.1 a i),
     fun b j => finSum m (fun a => Cinv b a *ₖ u.2 a j))
  left_inv := fun u => by
    apply Prod.ext
    · funext c i; dsimp only
      have h1 : finSum m (fun b => C b c *ₖ finSum m (fun a => Cinv a b *ₖ u.1 a i)) =
          finSum m (fun a => (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ u.1 a i) := by
        calc finSum m (fun b => C b c *ₖ finSum m (fun a => Cinv a b *ₖ u.1 a i))
            = finSum m (fun b => finSum m (fun a => C b c *ₖ (Cinv a b *ₖ u.1 a i))) := by
                apply finSum_congr; intro b; rw [← finSum_mul_left]
          _ = finSum m (fun a => finSum m (fun b => C b c *ₖ (Cinv a b *ₖ u.1 a i))) :=
                finSum_swap m m _
          _ = finSum m (fun a => (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ u.1 a i) := by
                apply finSum_congr; intro a; rw [← finSum_mul_right]
                apply finSum_congr; intro b
                rw [← KField.mul_assoc, KField.mul_comm (C b c) (Cinv a b)]
      rw [h1]
      have h2 : finSum m (fun a => (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ u.1 a i) =
          finSum m (fun a => if a = c then u.1 c i else KField.zero) := by
        apply finSum_congr; intro a; rw [hL a c]
        by_cases hac : a = c
        · subst hac; simp [KField.one_mul]
        · simp [hac, kzero_mul]
      rw [h2, finSum_single]
    · funext c j; dsimp only
      have h1 : finSum m (fun b => Cinv c b *ₖ finSum m (fun a => C b a *ₖ u.2 a j)) =
          finSum m (fun a => (finSum m (fun b => Cinv c b *ₖ C b a)) *ₖ u.2 a j) := by
        calc finSum m (fun b => Cinv c b *ₖ finSum m (fun a => C b a *ₖ u.2 a j))
            = finSum m (fun b => finSum m (fun a => Cinv c b *ₖ (C b a *ₖ u.2 a j))) := by
                apply finSum_congr; intro b; rw [← finSum_mul_left]
          _ = finSum m (fun a => finSum m (fun b => Cinv c b *ₖ (C b a *ₖ u.2 a j))) :=
                finSum_swap m m _
          _ = finSum m (fun a => (finSum m (fun b => Cinv c b *ₖ C b a)) *ₖ u.2 a j) := by
                apply finSum_congr; intro a; rw [← finSum_mul_right]
                apply finSum_congr; intro b; rw [← KField.mul_assoc]
      rw [h1]
      have h2 : finSum m (fun a => (finSum m (fun b => Cinv c b *ₖ C b a)) *ₖ u.2 a j) =
          finSum m (fun a => if c = a then u.2 c j else KField.zero) := by
        apply finSum_congr; intro a; rw [hL c a]
        by_cases hca : c = a
        · subst hca; simp [KField.one_mul]
        · simp [hca, kzero_mul]
      rw [h2, finSum_single_symm]
  right_inv := fun u => by
    apply Prod.ext
    · funext c i; dsimp only
      have h1 : finSum m (fun b => Cinv b c *ₖ finSum m (fun a => C a b *ₖ u.1 a i)) =
          finSum m (fun a => (finSum m (fun b => C a b *ₖ Cinv b c)) *ₖ u.1 a i) := by
        calc finSum m (fun b => Cinv b c *ₖ finSum m (fun a => C a b *ₖ u.1 a i))
            = finSum m (fun b => finSum m (fun a => Cinv b c *ₖ (C a b *ₖ u.1 a i))) := by
                apply finSum_congr; intro b; rw [← finSum_mul_left]
          _ = finSum m (fun a => finSum m (fun b => Cinv b c *ₖ (C a b *ₖ u.1 a i))) :=
                finSum_swap m m _
          _ = finSum m (fun a => (finSum m (fun b => C a b *ₖ Cinv b c)) *ₖ u.1 a i) := by
                apply finSum_congr; intro a; rw [← finSum_mul_right]
                apply finSum_congr; intro b
                rw [← KField.mul_assoc, KField.mul_comm (Cinv b c) (C a b)]
      rw [h1]
      have h2 : finSum m (fun a => (finSum m (fun b => C a b *ₖ Cinv b c)) *ₖ u.1 a i) =
          finSum m (fun a => if a = c then u.1 c i else KField.zero) := by
        apply finSum_congr; intro a; rw [hR a c]
        by_cases hac : a = c
        · subst hac; simp [KField.one_mul]
        · simp [hac, kzero_mul]
      rw [h2, finSum_single]
    · funext c j; dsimp only
      have h1 : finSum m (fun b => C c b *ₖ finSum m (fun a => Cinv b a *ₖ u.2 a j)) =
          finSum m (fun a => (finSum m (fun b => C c b *ₖ Cinv b a)) *ₖ u.2 a j) := by
        calc finSum m (fun b => C c b *ₖ finSum m (fun a => Cinv b a *ₖ u.2 a j))
            = finSum m (fun b => finSum m (fun a => C c b *ₖ (Cinv b a *ₖ u.2 a j))) := by
                apply finSum_congr; intro b; rw [← finSum_mul_left]
          _ = finSum m (fun a => finSum m (fun b => C c b *ₖ (Cinv b a *ₖ u.2 a j))) :=
                finSum_swap m m _
          _ = finSum m (fun a => (finSum m (fun b => C c b *ₖ Cinv b a)) *ₖ u.2 a j) := by
                apply finSum_congr; intro a; rw [← finSum_mul_right]
                apply finSum_congr; intro b; rw [← KField.mul_assoc]
      rw [h1]
      have h2 : finSum m (fun a => (finSum m (fun b => C c b *ₖ Cinv b a)) *ₖ u.2 a j) =
          finSum m (fun a => if c = a then u.2 c j else KField.zero) := by
        apply finSum_congr; intro a; rw [hR c a]
        by_cases hca : c = a
        · subst hca; simp [KField.one_mul]
        · simp [hca, kzero_mul]
      rw [h2, finSum_single_symm]
  map_add := fun u v => by
    apply Prod.ext
    · funext b i; dsimp only [KVecSpace.vadd, kvadd]; rw [← finSum_add]; apply finSum_congr; intro a; exact KField.left_distrib _ _ _
    · funext b j; dsimp only [KVecSpace.vadd, kvadd]; rw [← finSum_add]; apply finSum_congr; intro a; exact KField.left_distrib _ _ _
  map_smul := fun c u => by
    apply Prod.ext
    · funext b i; dsimp only [KVecSpace.vsmul, kvsmul]; rw [← finSum_mul_left]; apply finSum_congr; intro a
      rw [← KField.mul_assoc, KField.mul_comm (Cinv a b) c, KField.mul_assoc]
    · funext b j; dsimp only [KVecSpace.vsmul, kvsmul]; rw [← finSum_mul_left]; apply finSum_congr; intro a
      rw [← KField.mul_assoc, KField.mul_comm (C b a) c, KField.mul_assoc]
  preserves_A := fun u v => by
    change formA _ _ = formA u v
    unfold formA; dsimp only
    rw [finSum_swap m k, finSum_swap m k]
    apply finSum_congr; intro i
    rw [finSum_sub, finSum_sub]
    congr 1
    · -- ∑_b (∑_a Cinv a b * u1 a i) * (∑_c C b c * v2 c i) = ∑_a u1 a i * v2 a i
      calc finSum m (fun b => finSum m (fun a => Cinv a b *ₖ u.1 a i) *ₖ
            finSum m (fun c => C b c *ₖ v.2 c i.castSucc))
          = finSum m (fun b => finSum m (fun a => finSum m (fun c =>
              (Cinv a b *ₖ u.1 a i) *ₖ (C b c *ₖ v.2 c i.castSucc)))) := by
              apply finSum_congr; intro b
              rw [← finSum_mul_right]; apply finSum_congr; intro a
              rw [← finSum_mul_left]
        _ = finSum m (fun a => finSum m (fun b => finSum m (fun c =>
              (Cinv a b *ₖ u.1 a i) *ₖ (C b c *ₖ v.2 c i.castSucc)))) := finSum_swap m m _
        _ = finSum m (fun a => finSum m (fun c =>
              (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.1 a i *ₖ v.2 c i.castSucc))) := by
              apply finSum_congr; intro a
              rw [finSum_swap m m]
              apply finSum_congr; intro c
              rw [← finSum_mul_right]
              apply finSum_congr; intro b
              calc (Cinv a b *ₖ u.1 a i) *ₖ (C b c *ₖ v.2 c i.castSucc)
                  = Cinv a b *ₖ (u.1 a i *ₖ (C b c *ₖ v.2 c i.castSucc)) := KField.mul_assoc _ _ _
                _ = Cinv a b *ₖ (C b c *ₖ (u.1 a i *ₖ v.2 c i.castSucc)) := by
                    rw [← KField.mul_assoc (u.1 a i) (C b c), KField.mul_comm (u.1 a i) (C b c),
                        KField.mul_assoc]
                _ = (Cinv a b *ₖ C b c) *ₖ (u.1 a i *ₖ v.2 c i.castSucc) :=
                    (KField.mul_assoc _ _ _).symm
        _ = finSum m (fun a => u.1 a i *ₖ v.2 a i.castSucc) := by
              apply finSum_congr; intro a
              have h2 : finSum m (fun c =>
                  (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.1 a i *ₖ v.2 c i.castSucc)) =
                  finSum m (fun c => if a = c then u.1 a i *ₖ v.2 a i.castSucc else KField.zero) := by
                apply finSum_congr; intro c; rw [hL a c]
                by_cases hac : a = c
                · subst hac; simp [KField.one_mul]
                · simp [hac, kzero_mul]
              rw [h2, finSum_single_symm]
    · -- Symmetric second term
      congr 1
      calc finSum m (fun b => finSum m (fun c => C b c *ₖ u.2 c i.castSucc) *ₖ
            finSum m (fun a => Cinv a b *ₖ v.1 a i))
          = finSum m (fun b => finSum m (fun c => finSum m (fun a =>
              (C b c *ₖ u.2 c i.castSucc) *ₖ (Cinv a b *ₖ v.1 a i)))) := by
              apply finSum_congr; intro b
              rw [← finSum_mul_right]; apply finSum_congr; intro c
              rw [← finSum_mul_left]
        _ = finSum m (fun c => finSum m (fun b => finSum m (fun a =>
              (C b c *ₖ u.2 c i.castSucc) *ₖ (Cinv a b *ₖ v.1 a i)))) := finSum_swap m m _
        _ = finSum m (fun c => finSum m (fun a =>
              (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.2 c i.castSucc *ₖ v.1 a i))) := by
              apply finSum_congr; intro c
              rw [finSum_swap m m]
              apply finSum_congr; intro a
              rw [← finSum_mul_right]
              apply finSum_congr; intro b
              calc (C b c *ₖ u.2 c i.castSucc) *ₖ (Cinv a b *ₖ v.1 a i)
                  = C b c *ₖ (u.2 c i.castSucc *ₖ (Cinv a b *ₖ v.1 a i)) := KField.mul_assoc _ _ _
                _ = C b c *ₖ (Cinv a b *ₖ (u.2 c i.castSucc *ₖ v.1 a i)) := by
                    rw [← KField.mul_assoc (u.2 c i.castSucc) (Cinv a b),
                        KField.mul_comm (u.2 c i.castSucc) (Cinv a b), KField.mul_assoc]
                _ = (Cinv a b *ₖ C b c) *ₖ (u.2 c i.castSucc *ₖ v.1 a i) := by
                    rw [← KField.mul_assoc, KField.mul_comm (C b c) (Cinv a b)]
        _ = finSum m (fun c => u.2 c i.castSucc *ₖ v.1 c i) := by
              apply finSum_congr; intro c
              have h2 : finSum m (fun a =>
                  (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.2 c i.castSucc *ₖ v.1 a i)) =
                  finSum m (fun a => if a = c then u.2 c i.castSucc *ₖ v.1 c i else KField.zero) := by
                apply finSum_congr; intro a; rw [hL a c]
                by_cases hac : a = c
                · subst hac; simp [KField.one_mul]
                · simp [hac, kzero_mul]
              rw [h2, finSum_single]
  preserves_B := fun u v => by
    change formB _ _ = formB u v
    unfold formB; dsimp only
    rw [finSum_swap m k, finSum_swap m k]
    apply finSum_congr; intro i
    rw [finSum_sub, finSum_sub]
    congr 1
    · calc finSum m (fun b => finSum m (fun a => Cinv a b *ₖ u.1 a i) *ₖ
            finSum m (fun c => C b c *ₖ v.2 c i.succ))
          = finSum m (fun b => finSum m (fun a => finSum m (fun c =>
              (Cinv a b *ₖ u.1 a i) *ₖ (C b c *ₖ v.2 c i.succ)))) := by
              apply finSum_congr; intro b
              rw [← finSum_mul_right]; apply finSum_congr; intro a
              rw [← finSum_mul_left]
        _ = finSum m (fun a => finSum m (fun b => finSum m (fun c =>
              (Cinv a b *ₖ u.1 a i) *ₖ (C b c *ₖ v.2 c i.succ)))) := finSum_swap m m _
        _ = finSum m (fun a => finSum m (fun c =>
              (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.1 a i *ₖ v.2 c i.succ))) := by
              apply finSum_congr; intro a
              rw [finSum_swap m m]
              apply finSum_congr; intro c
              rw [← finSum_mul_right]
              apply finSum_congr; intro b
              calc (Cinv a b *ₖ u.1 a i) *ₖ (C b c *ₖ v.2 c i.succ)
                  = Cinv a b *ₖ (u.1 a i *ₖ (C b c *ₖ v.2 c i.succ)) := KField.mul_assoc _ _ _
                _ = Cinv a b *ₖ (C b c *ₖ (u.1 a i *ₖ v.2 c i.succ)) := by
                    rw [← KField.mul_assoc (u.1 a i) (C b c), KField.mul_comm (u.1 a i) (C b c),
                        KField.mul_assoc]
                _ = (Cinv a b *ₖ C b c) *ₖ (u.1 a i *ₖ v.2 c i.succ) :=
                    (KField.mul_assoc _ _ _).symm
        _ = finSum m (fun a => u.1 a i *ₖ v.2 a i.succ) := by
              apply finSum_congr; intro a
              have h2 : finSum m (fun c =>
                  (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.1 a i *ₖ v.2 c i.succ)) =
                  finSum m (fun c => if a = c then u.1 a i *ₖ v.2 a i.succ else KField.zero) := by
                apply finSum_congr; intro c; rw [hL a c]
                by_cases hac : a = c
                · subst hac; simp [KField.one_mul]
                · simp [hac, kzero_mul]
              rw [h2, finSum_single_symm]
    · congr 1
      calc finSum m (fun b => finSum m (fun c => C b c *ₖ u.2 c i.succ) *ₖ
            finSum m (fun a => Cinv a b *ₖ v.1 a i))
          = finSum m (fun b => finSum m (fun c => finSum m (fun a =>
              (C b c *ₖ u.2 c i.succ) *ₖ (Cinv a b *ₖ v.1 a i)))) := by
              apply finSum_congr; intro b
              rw [← finSum_mul_right]; apply finSum_congr; intro c
              rw [← finSum_mul_left]
        _ = finSum m (fun c => finSum m (fun b => finSum m (fun a =>
              (C b c *ₖ u.2 c i.succ) *ₖ (Cinv a b *ₖ v.1 a i)))) := finSum_swap m m _
        _ = finSum m (fun c => finSum m (fun a =>
              (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.2 c i.succ *ₖ v.1 a i))) := by
              apply finSum_congr; intro c
              rw [finSum_swap m m]
              apply finSum_congr; intro a
              rw [← finSum_mul_right]
              apply finSum_congr; intro b
              calc (C b c *ₖ u.2 c i.succ) *ₖ (Cinv a b *ₖ v.1 a i)
                  = C b c *ₖ (u.2 c i.succ *ₖ (Cinv a b *ₖ v.1 a i)) := KField.mul_assoc _ _ _
                _ = C b c *ₖ (Cinv a b *ₖ (u.2 c i.succ *ₖ v.1 a i)) := by
                    rw [← KField.mul_assoc (u.2 c i.succ) (Cinv a b),
                        KField.mul_comm (u.2 c i.succ) (Cinv a b), KField.mul_assoc]
                _ = (Cinv a b *ₖ C b c) *ₖ (u.2 c i.succ *ₖ v.1 a i) := by
                    rw [← KField.mul_assoc, KField.mul_comm (C b c) (Cinv a b)]
        _ = finSum m (fun c => u.2 c i.succ *ₖ v.1 c i) := by
              apply finSum_congr; intro c
              have h2 : finSum m (fun a =>
                  (finSum m (fun b => Cinv a b *ₖ C b c)) *ₖ (u.2 c i.succ *ₖ v.1 a i)) =
                  finSum m (fun a => if a = c then u.2 c i.succ *ₖ v.1 c i else KField.zero) := by
                apply finSum_congr; intro a; rw [hL a c]
                by_cases hac : a = c
                · subst hac; simp [KField.one_mul]
                · simp [hac, kzero_mul]
              rw [h2, finSum_single]

/-- Symmetric block-Hankel shear operator `P → Q`. -/
def hankelApply (H : Fin m → Fin m → Fin (2 * k) → K)
    (p : Fin m → Fin k → K) (a : Fin m) (j : Fin (k + 1)) : K :=
  finSum m (fun b => finSum k (fun i =>
    H a b ⟨i.val + j.val, by omega⟩ *ₖ p b i))

/-- Symmetric block-Hankel shear automorphism `(p, q) ↦ (p, q + H(p))`. -/
def autHankelShear (H : Fin m → Fin m → Fin (2 * k) → K)
    (hsym : ∀ a b r, H a b r = H b a r) :
    AutPencil (kroneckerPencil K m k) where
  toFun := fun u => (u.1, fun a j => u.2 a j +ₖ hankelApply H u.1 a j)
  invFun := fun u => (u.1, fun a j => u.2 a j -ₖ hankelApply H u.1 a j)
  left_inv := fun u => by
    apply Prod.ext
    · rfl
    · funext a j; exact kadd_sub_cancel _ _
  right_inv := fun u => by
    apply Prod.ext
    · rfl
    · funext a j; exact ksub_add_cancel _ _
  map_add := fun u v => by
    apply Prod.ext
    · rfl
    · funext a j
      have hH : hankelApply H (fun b i => u.1 b i +ₖ v.1 b i) a j =
          hankelApply H u.1 a j +ₖ hankelApply H v.1 a j := by
        unfold hankelApply
        rw [← finSum_add]; apply finSum_congr; intro b
        rw [← finSum_add]; apply finSum_congr; intro i
        exact KField.left_distrib _ _ _
      change (u.2 a j +ₖ v.2 a j) +ₖ hankelApply H (fun b i => u.1 b i +ₖ v.1 b i) a j =
          (u.2 a j +ₖ hankelApply H u.1 a j) +ₖ (v.2 a j +ₖ hankelApply H v.1 a j)
      rw [hH]
      calc (u.2 a j +ₖ v.2 a j) +ₖ (hankelApply H u.1 a j +ₖ hankelApply H v.1 a j)
          = u.2 a j +ₖ (v.2 a j +ₖ (hankelApply H u.1 a j +ₖ hankelApply H v.1 a j)) :=
              KField.add_assoc _ _ _
        _ = u.2 a j +ₖ (hankelApply H u.1 a j +ₖ (v.2 a j +ₖ hankelApply H v.1 a j)) := by
              rw [← KField.add_assoc (v.2 a j) (hankelApply H u.1 a j),
                  KField.add_comm (v.2 a j) (hankelApply H u.1 a j), KField.add_assoc]
        _ = (u.2 a j +ₖ hankelApply H u.1 a j) +ₖ (v.2 a j +ₖ hankelApply H v.1 a j) :=
              (KField.add_assoc _ _ _).symm
  map_smul := fun c u => by
    apply Prod.ext
    · rfl
    · funext a j
      have hH : hankelApply H (fun b i => c *ₖ u.1 b i) a j = c *ₖ hankelApply H u.1 a j := by
        unfold hankelApply
        rw [← finSum_mul_left]; apply finSum_congr; intro b
        rw [← finSum_mul_left]; apply finSum_congr; intro i
        rw [← KField.mul_assoc, KField.mul_comm _ c, KField.mul_assoc]
      change (c *ₖ u.2 a j) +ₖ hankelApply H (fun b i => c *ₖ u.1 b i) a j =
          c *ₖ (u.2 a j +ₖ hankelApply H u.1 a j)
      rw [hH, KField.left_distrib]
  preserves_A := fun u v => by
    change formA _ _ = formA u v
    unfold formA
    have hsplit : finSum m (fun a => finSum k (fun i =>
        (u.1 a i *ₖ (v.2 a i.castSucc +ₖ hankelApply H v.1 a i.castSucc)) -ₖ
        ((u.2 a i.castSucc +ₖ hankelApply H u.1 a i.castSucc) *ₖ v.1 a i))) =
        finSum m (fun a => finSum k (fun i =>
          (u.1 a i *ₖ v.2 a i.castSucc) -ₖ (u.2 a i.castSucc *ₖ v.1 a i))) +ₖ
        finSum m (fun a => finSum k (fun i =>
          (u.1 a i *ₖ hankelApply H v.1 a i.castSucc) -ₖ
          (hankelApply H u.1 a i.castSucc *ₖ v.1 a i))) := by
      rw [← finSum_add]; apply finSum_congr; intro a
      rw [← finSum_add]; apply finSum_congr; intro i
      rw [KField.left_distrib, kright_distrib, kneg_add]
      calc (u.1 a i *ₖ v.2 a i.castSucc +ₖ u.1 a i *ₖ hankelApply H v.1 a i.castSucc) +ₖ
            (⊝(u.2 a i.castSucc *ₖ v.1 a i) +ₖ ⊝(hankelApply H u.1 a i.castSucc *ₖ v.1 a i))
          = u.1 a i *ₖ v.2 a i.castSucc +ₖ
            (u.1 a i *ₖ hankelApply H v.1 a i.castSucc +ₖ
            (⊝(u.2 a i.castSucc *ₖ v.1 a i) +ₖ ⊝(hankelApply H u.1 a i.castSucc *ₖ v.1 a i))) :=
            KField.add_assoc _ _ _
        _ = u.1 a i *ₖ v.2 a i.castSucc +ₖ
            (⊝(u.2 a i.castSucc *ₖ v.1 a i) +ₖ
            (u.1 a i *ₖ hankelApply H v.1 a i.castSucc +ₖ
             ⊝(hankelApply H u.1 a i.castSucc *ₖ v.1 a i))) := by
            rw [← KField.add_assoc (u.1 a i *ₖ hankelApply H v.1 a i.castSucc)
                  (⊝(u.2 a i.castSucc *ₖ v.1 a i)),
                KField.add_comm (u.1 a i *ₖ hankelApply H v.1 a i.castSucc)
                  (⊝(u.2 a i.castSucc *ₖ v.1 a i)), KField.add_assoc]
        _ = ((u.1 a i *ₖ v.2 a i.castSucc) -ₖ (u.2 a i.castSucc *ₖ v.1 a i)) +ₖ
            ((u.1 a i *ₖ hankelApply H v.1 a i.castSucc) -ₖ
             (hankelApply H u.1 a i.castSucc *ₖ v.1 a i)) :=
            (KField.add_assoc _ _ _).symm
    rw [hsplit]
    have hcancel : finSum m (fun a => finSum k (fun i =>
        (u.1 a i *ₖ hankelApply H v.1 a i.castSucc) -ₖ
        (hankelApply H u.1 a i.castSucc *ₖ v.1 a i))) = KField.zero := by
      have heq : finSum m (fun a => finSum k (fun i => u.1 a i *ₖ hankelApply H v.1 a i.castSucc)) =
          finSum m (fun a => finSum k (fun i => hankelApply H u.1 a i.castSucc *ₖ v.1 a i)) := by
        unfold hankelApply
        calc finSum m (fun a => finSum k (fun i => u.1 a i *ₖ
              finSum m (fun b => finSum k (fun l => H a b ⟨l.val + i.val, by omega⟩ *ₖ v.1 b l))))
            = finSum m (fun a => finSum m (fun b => finSum k (fun i => finSum k (fun l =>
                u.1 a i *ₖ (H a b ⟨l.val + i.val, by omega⟩ *ₖ v.1 b l))))) := by
                apply finSum_congr; intro a
                have h1 : finSum k (fun i => u.1 a i *ₖ
                    finSum m (fun b => finSum k (fun l => H a b ⟨l.val + i.val, by omega⟩ *ₖ v.1 b l))) =
                    finSum k (fun i => finSum m (fun b => finSum k (fun l =>
                      u.1 a i *ₖ (H a b ⟨l.val + i.val, by omega⟩ *ₖ v.1 b l)))) := by
                  apply finSum_congr; intro i
                  rw [← finSum_mul_left]; apply finSum_congr; intro b; rw [← finSum_mul_left]
                rw [h1, finSum_swap k m]
          _ = finSum m (fun b => finSum m (fun a => finSum k (fun l => finSum k (fun i =>
                (H b a ⟨i.val + l.val, by omega⟩ *ₖ u.1 a i) *ₖ v.1 b l)))) := by
                rw [finSum_swap m m]
                apply finSum_congr; intro b
                apply finSum_congr; intro a
                rw [finSum_swap k k]
                apply finSum_congr; intro l
                apply finSum_congr; intro i
                have hidx : (⟨l.val + i.val, by omega⟩ : Fin (2 * k)) = ⟨i.val + l.val, by omega⟩ :=
                  Fin.ext (Nat.add_comm l.val i.val)
                rw [hidx, hsym a b, ← KField.mul_assoc, KField.mul_comm (u.1 a i)]
          _ = finSum m (fun b => finSum k (fun l =>
                finSum m (fun a => finSum k (fun i =>
                  H b a ⟨i.val + l.val, by omega⟩ *ₖ u.1 a i)) *ₖ v.1 b l)) := by
                apply finSum_congr; intro b
                rw [finSum_swap m k]
                apply finSum_congr; intro l
                rw [← finSum_mul_right]; apply finSum_congr; intro a
                rw [← finSum_mul_right]
      have hsub : finSum m (fun a => finSum k (fun i =>
          (u.1 a i *ₖ hankelApply H v.1 a i.castSucc) -ₖ
          (hankelApply H u.1 a i.castSucc *ₖ v.1 a i))) =
          finSum m (fun a => finSum k (fun i => u.1 a i *ₖ hankelApply H v.1 a i.castSucc)) -ₖ
          finSum m (fun a => finSum k (fun i => hankelApply H u.1 a i.castSucc *ₖ v.1 a i)) := by
        rw [← finSum_sub]; apply finSum_congr; intro a; rw [← finSum_sub]
      rw [hsub, heq, ksub_self]
    rw [hcancel, kadd_zero]
  preserves_B := fun u v => by
    change formB _ _ = formB u v
    unfold formB; dsimp only
    have hsplit : finSum m (fun a => finSum k (fun i =>
        (u.1 a i *ₖ (v.2 a i.succ +ₖ hankelApply H v.1 a i.succ)) -ₖ
        ((u.2 a i.succ +ₖ hankelApply H u.1 a i.succ) *ₖ v.1 a i))) =
        finSum m (fun a => finSum k (fun i =>
          (u.1 a i *ₖ v.2 a i.succ) -ₖ (u.2 a i.succ *ₖ v.1 a i))) +ₖ
        finSum m (fun a => finSum k (fun i =>
          (u.1 a i *ₖ hankelApply H v.1 a i.succ) -ₖ
          (hankelApply H u.1 a i.succ *ₖ v.1 a i))) := by
      rw [← finSum_add]; apply finSum_congr; intro a
      rw [← finSum_add]; apply finSum_congr; intro i
      rw [KField.left_distrib, kright_distrib, kneg_add]
      calc (u.1 a i *ₖ v.2 a i.succ +ₖ u.1 a i *ₖ hankelApply H v.1 a i.succ) +ₖ
            (⊝(u.2 a i.succ *ₖ v.1 a i) +ₖ ⊝(hankelApply H u.1 a i.succ *ₖ v.1 a i))
          = u.1 a i *ₖ v.2 a i.succ +ₖ
            (u.1 a i *ₖ hankelApply H v.1 a i.succ +ₖ
            (⊝(u.2 a i.succ *ₖ v.1 a i) +ₖ ⊝(hankelApply H u.1 a i.succ *ₖ v.1 a i))) :=
            KField.add_assoc _ _ _
        _ = u.1 a i *ₖ v.2 a i.succ +ₖ
            (⊝(u.2 a i.succ *ₖ v.1 a i) +ₖ
            (u.1 a i *ₖ hankelApply H v.1 a i.succ +ₖ
             ⊝(hankelApply H u.1 a i.succ *ₖ v.1 a i))) := by
            rw [← KField.add_assoc (u.1 a i *ₖ hankelApply H v.1 a i.succ)
                  (⊝(u.2 a i.succ *ₖ v.1 a i)),
                KField.add_comm (u.1 a i *ₖ hankelApply H v.1 a i.succ)
                  (⊝(u.2 a i.succ *ₖ v.1 a i)), KField.add_assoc]
        _ = ((u.1 a i *ₖ v.2 a i.succ) -ₖ (u.2 a i.succ *ₖ v.1 a i)) +ₖ
            ((u.1 a i *ₖ hankelApply H v.1 a i.succ) -ₖ
             (hankelApply H u.1 a i.succ *ₖ v.1 a i)) :=
            (KField.add_assoc _ _ _).symm
    rw [hsplit]
    have hcancel : finSum m (fun a => finSum k (fun i =>
        (u.1 a i *ₖ hankelApply H v.1 a i.succ) -ₖ
        (hankelApply H u.1 a i.succ *ₖ v.1 a i))) = KField.zero := by
      have heq : finSum m (fun a => finSum k (fun i => u.1 a i *ₖ hankelApply H v.1 a i.succ)) =
          finSum m (fun a => finSum k (fun i => hankelApply H u.1 a i.succ *ₖ v.1 a i)) := by
        unfold hankelApply
        calc finSum m (fun a => finSum k (fun i => u.1 a i *ₖ
              finSum m (fun b => finSum k (fun l => H a b ⟨l.val + (i.val + 1), by omega⟩ *ₖ v.1 b l))))
            = finSum m (fun a => finSum m (fun b => finSum k (fun i => finSum k (fun l =>
                u.1 a i *ₖ (H a b ⟨l.val + (i.val + 1), by omega⟩ *ₖ v.1 b l))))) := by
                apply finSum_congr; intro a
                have h1 : finSum k (fun i => u.1 a i *ₖ
                    finSum m (fun b => finSum k (fun l => H a b ⟨l.val + (i.val + 1), by omega⟩ *ₖ v.1 b l))) =
                    finSum k (fun i => finSum m (fun b => finSum k (fun l =>
                      u.1 a i *ₖ (H a b ⟨l.val + (i.val + 1), by omega⟩ *ₖ v.1 b l)))) := by
                  apply finSum_congr; intro i
                  rw [← finSum_mul_left]; apply finSum_congr; intro b; rw [← finSum_mul_left]
                rw [h1, finSum_swap k m]
          _ = finSum m (fun b => finSum m (fun a => finSum k (fun l => finSum k (fun i =>
                (H b a ⟨i.val + (l.val + 1), by omega⟩ *ₖ u.1 a i) *ₖ v.1 b l)))) := by
                rw [finSum_swap m m]
                apply finSum_congr; intro b
                apply finSum_congr; intro a
                rw [finSum_swap k k]
                apply finSum_congr; intro l
                apply finSum_congr; intro i
                have hidx : (⟨l.val + (i.val + 1), by omega⟩ : Fin (2 * k)) =
                    ⟨i.val + (l.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx, hsym a b, ← KField.mul_assoc, KField.mul_comm (u.1 a i)]
          _ = finSum m (fun b => finSum k (fun l =>
                finSum m (fun a => finSum k (fun i =>
                  H b a ⟨i.val + (l.val + 1), by omega⟩ *ₖ u.1 a i)) *ₖ v.1 b l)) := by
                apply finSum_congr; intro b
                rw [finSum_swap m k]
                apply finSum_congr; intro l
                rw [← finSum_mul_right]; apply finSum_congr; intro a
                rw [← finSum_mul_right]
      have hsub : finSum m (fun a => finSum k (fun i =>
          (u.1 a i *ₖ hankelApply H v.1 a i.succ) -ₖ
          (hankelApply H u.1 a i.succ *ₖ v.1 a i))) =
          finSum m (fun a => finSum k (fun i => u.1 a i *ₖ hankelApply H v.1 a i.succ)) -ₖ
          finSum m (fun a => finSum k (fun i => hankelApply H u.1 a i.succ *ₖ v.1 a i)) := by
        rw [← finSum_sub]; apply finSum_congr; intro a; rw [← finSum_sub]
      rw [hsub, heq, ksub_self]
    rw [hcancel, kadd_zero]

/-! ### Surjectivity of Symmetric Block-Hankel Shear for Any Nonzero `p` -/

/-- Strong-recursion solver for a single `(k+1) × k` Hankel system `∑_i h(i+j) * p_i = t_j`,
    given the largest index `i₀` where `p_{i₀} ≠ 0` (so `p_i = 0` for `i > i₀`). -/
def solveSingleHankel (p : Fin k → K) (t : Fin (k + 1) → K) (i₀ : Fin k) : Nat → K
  | r =>
    if h1 : r < i₀.val then KField.zero
    else if h2 : r - i₀.val < k + 1 then
      let j := r - i₀.val
      KField.inv (p i₀) *ₖ
        (t ⟨j, h2⟩ -ₖ finSum i₀.val (fun s =>
          have hlt : s.val + j < r := by omega
          solveSingleHankel p t i₀ (s.val + j) *ₖ p ⟨s.val, by omega⟩))
    else KField.zero
termination_by r => r

theorem solveSingleHankel_eq (p : Fin k → K) (t : Fin (k + 1) → K) (i₀ : Fin k)
    (hp0 : p i₀ ≠ KField.zero)
    (hmax : ∀ i : Fin k, i₀.val < i.val → p i = KField.zero)
    (j : Fin (k + 1)) :
    finSum k (fun i => solveSingleHankel p t i₀ (i.val + j.val) *ₖ p i) = t j := by
  -- Split finSum k at i₀: terms with i > i₀ vanish because p i = 0!
  have hsplit : ∀ (n : Nat) (hn : n ≤ k) (hi0 : i₀.val < n),
      finSum n (fun i => solveSingleHankel p t i₀ (i.val + j.val) *ₖ p ⟨i.val, by omega⟩) =
      finSum i₀.val (fun s => solveSingleHankel p t i₀ (s.val + j.val) *ₖ p ⟨s.val, by omega⟩) +ₖ
      (solveSingleHankel p t i₀ (i₀.val + j.val) *ₖ p i₀) := by
    intro n
    induction n with
    | zero => intro _ hi0; omega
    | succ n ih =>
      intro hn hi0
      simp only [finSum]
      by_cases heq : n = i₀.val
      · subst heq
        rfl
      · have hgt : i₀.val < n := by omega
        have hzero : p ⟨(Fin.last n).val, by simp [Fin.last]; omega⟩ = KField.zero :=
          hmax ⟨(Fin.last n).val, by simp [Fin.last]; omega⟩ (by simp [Fin.last]; omega)
        rw [hzero, kmul_zero, kadd_zero]
        exact ih (by omega) hgt
  have hsum := hsplit k (Nat.le_refl k) i₀.isLt
  have hcongr : finSum k (fun i => solveSingleHankel p t i₀ (i.val + j.val) *ₖ p i) =
      finSum k (fun i => solveSingleHankel p t i₀ (i.val + j.val) *ₖ p ⟨i.val, i.isLt⟩) := by
    apply finSum_congr; intro i; rfl
  rw [hcongr, hsum]
  -- Unfold solveSingleHankel at r = i₀.val + j.val
  have hunfold : solveSingleHankel p t i₀ (i₀.val + j.val) =
      KField.inv (p i₀) *ₖ
        (t j -ₖ finSum i₀.val (fun s =>
          solveSingleHankel p t i₀ (s.val + j.val) *ₖ p ⟨s.val, by omega⟩)) := by
    rw [solveSingleHankel]
    have h1 : ¬ (i₀.val + j.val < i₀.val) := by omega
    have h2 : i₀.val + j.val - i₀.val < k + 1 := by omega
    simp only [h1, ↓reduceDIte, h2]
    have hsub : i₀.val + j.val - i₀.val = j.val := by omega
    simp only [hsub]
  rw [hunfold, KField.mul_assoc, KField.mul_comm (t j -ₖ _) (p i₀), ← KField.mul_assoc,
      kinv_mul_cancel hp0, KField.one_mul, KField.add_comm, ksub_add_cancel]

/-- Existence of a largest nonzero index in any nonzero vector `p : Fin k → K`. -/
theorem exists_max_nonzero {k : Nat} (p : Fin k → K) (hp : ∃ i, p i ≠ KField.zero) :
    ∃ i₀ : Fin k, p i₀ ≠ KField.zero ∧ ∀ i : Fin k, i₀.val < i.val → p i = KField.zero := by
  induction k with
  | zero => rcases hp with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    by_cases hlast : p (Fin.last k) ≠ KField.zero
    · exact ⟨Fin.last k, hlast, fun i hi => by simp [Fin.last] at hi; omega⟩
    · have hlast0 : p (Fin.last k) = KField.zero := Classical.byContradiction (fun h => hlast h)
      have hp' : ∃ i : Fin k, p i.castSucc ≠ KField.zero := by
        rcases hp with ⟨i, hi⟩
        by_cases hlt : i.val < k
        · exact ⟨⟨i.val, hlt⟩, by simpa using hi⟩
        · have heq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          rw [heq] at hi; exact absurd hlast0 hi
      rcases ih (fun i => p i.castSucc) hp' with ⟨i₀, hi0, hmax⟩
      refine ⟨i₀.castSucc, hi0, fun i hi => ?_⟩
      by_cases hlt : i.val < k
      · exact hmax ⟨i.val, hlt⟩ hi
      · have heq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        rw [heq]; exact hlast0

/-- For ANY nonzero `p : Fin m → Fin k → K` and ANY `q : Fin m → Fin (k + 1) → K`,
    there exists a symmetric block-Hankel tensor `H` with `hankelApply H p = q`! -/
theorem hankel_surjective (p : Fin m → Fin k → K)
    (hp : ∃ a i, p a i ≠ KField.zero) (q : Fin m → Fin (k + 1) → K) :
    ∃ (H : Fin m → Fin m → Fin (2 * k) → K),
      (∀ a b r, H a b r = H b a r) ∧ hankelApply H p = q := by
  rcases hp with ⟨a₀, i₁, hi1⟩
  rcases exists_max_nonzero (p a₀) ⟨i₁, hi1⟩ with ⟨i₀, hi0, hmax⟩
  -- For each b ≠ a₀, solve H_{b, a₀} * p_{a₀} = q_b
  let hb : Fin m → Nat → K := fun b r => solveSingleHankel (p a₀) (q b) i₀ r
  -- Residual for row a₀ after setting H_{a₀, c} = H_{c, a₀} = hb c for c ≠ a₀:
  let res : Fin (k + 1) → K := fun j =>
    q a₀ j -ₖ finSum m (fun c =>
      if c = a₀ then KField.zero
      else finSum k (fun i => hb c (i.val + j.val) *ₖ p c i))
  let ha0 : Nat → K := solveSingleHankel (p a₀) res i₀
  let H : Fin m → Fin m → Fin (2 * k) → K := fun a b r =>
    if a = a₀ ∧ b = a₀ then ha0 r.val
    else if b = a₀ then hb a r.val
    else if a = a₀ then hb b r.val
    else KField.zero
  refine ⟨H, ?_, ?_⟩
  · intro a b r
    dsimp [H]
    by_cases ha : a = a₀ <;> by_cases hb' : b = a₀ <;> simp [ha, hb']
  · funext a j
    unfold hankelApply
    by_cases ha : a = a₀
    · subst ha
      -- Row a₀: sum over b splits into b = a₀ (ha0) + b ≠ a₀ (hb b)
      have hsum : finSum m (fun b => finSum k (fun i =>
          H a b ⟨i.val + j.val, by omega⟩ *ₖ p b i)) =
          finSum k (fun i => ha0 (i.val + j.val) *ₖ p a i) +ₖ
          finSum m (fun c => if c = a then KField.zero
            else finSum k (fun i => hb c (i.val + j.val) *ₖ p c i)) := by
        have h1 : ∀ b, finSum k (fun i => H a b ⟨i.val + j.val, by omega⟩ *ₖ p b i) =
            (if b = a then finSum k (fun i => ha0 (i.val + j.val) *ₖ p a i) else KField.zero) +ₖ
            (if b = a then KField.zero else finSum k (fun i => hb b (i.val + j.val) *ₖ p b i)) := by
          intro b
          by_cases hba : b = a
          · subst hba
            simp only [↓reduceIte, kadd_zero]
            apply finSum_congr; intro i; simp [H]
          · simp only [hba, ↓reduceIte, KField.zero_add]
            apply finSum_congr; intro i; simp [H, hba]
        rw [finSum_congr h1, finSum_add, finSum_single]
      rw [hsum]
      have hsolve : finSum k (fun i => ha0 (i.val + j.val) *ₖ p a i) = res j :=
        solveSingleHankel_eq (p a) res i₀ hi0 hmax j
      rw [hsolve]; exact ksub_add_cancel _ _
    · -- Row a ≠ a₀: only b = a₀ contributes!
      have h1 : ∀ b, finSum k (fun i => H a b ⟨i.val + j.val, by omega⟩ *ₖ p b i) =
          if b = a₀ then finSum k (fun i => hb a (i.val + j.val) *ₖ p a₀ i) else KField.zero := by
        intro b
        by_cases hba : b = a₀
        · subst hba
          simp only [↓reduceIte]
          apply finSum_congr; intro i; simp [H, ha]
        · simp only [hba, ↓reduceIte]
          apply finSum_eq_zero; intro i; simp [H, ha, hba, kzero_mul]
      rw [finSum_congr h1, finSum_single]
      exact solveSingleHankel_eq (p a₀) (q a) i₀ hi0 hmax j

/-! ### Complete Resolution of Problem 5.2 for Single Kronecker Blocks `K(k)` (`m = 1`) -/

/-- Exact partition of `K(k)` (`k ≥ 1`) into `Aut(K(k), J)`-orbits:
    1. `{(0, 0)}` (the zero orbit);
    2. Punctured lines `K^× · (0, q)` in `Q \ {0}` (parametrized by `ℙ^k(K)`);
    3. Affine-cone cylinders `(K^× · p) × Q` for `p ∈ P \ {0}` (parametrized by `ℙ^{k-1}(K)`). -/
theorem kronecker_single_orbit_iff (hk : k ≥ 1) (u v : KVec K 1 k) :
    InSameOrbit (kroneckerPencil K 1 k) u v ↔
    ((u.1 = (fun _ _ => KField.zero) ∧ v.1 = (fun _ _ => KField.zero) ∧
      ∃ c : K, c ≠ KField.zero ∧ v.2 = fun a j => c *ₖ u.2 a j) ∨
     (u.1 ≠ (fun _ _ => KField.zero) ∧ v.1 ≠ (fun _ _ => KField.zero) ∧
      ∃ c : K, c ≠ KField.zero ∧ v.1 = fun a i => c *ₖ u.1 a i)) := by
  let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  constructor
  · rintro ⟨φ, rfl⟩
    let c : K := autQMat φ z0 z0
    let cinv : K := autQMat φ.symm z0 z0
    have hcinv : c *ₖ cinv = KField.one := by
      have h := autQMat_mul_symm φ z0 z0
      rw [finSum_one] at h
      simp only [↓reduceIte] at h
      exact h
    have hc_ne : c ≠ KField.zero := by
      intro h; rw [h, kzero_mul] at hcinv; exact KField.zero_ne_one hcinv
    have hcinv_ne : cinv ≠ KField.zero := by
      intro h; rw [h, kmul_zero] at hcinv; exact KField.zero_ne_one hcinv
    have hP : (φ.toFun u).1 = fun a i => cinv *ₖ u.1 a i := by
      funext a i
      have ha : a = z0 := Fin.ext (by omega)
      subst ha
      have h := aut_map_P_component φ u z0 i
      rw [finSum_one] at h
      exact h
    by_cases hu : u.1 = (fun _ _ => KField.zero)
    · left
      refine ⟨hu, ?_, c, hc_ne, ?_⟩
      · rw [hP, hu]; funext a i; exact kmul_zero _
      · have hu_eq : u = (fun _ _ => KField.zero, u.2) := Prod.ext hu rfl
        rw [hu_eq, aut_map_Q_vector]
        funext a j
        have ha : a = z0 := Fin.ext (by omega)
        subst ha
        dsimp only
        rw [finSum_one]
    · right
      refine ⟨hu, ?_, cinv, hcinv_ne, hP⟩
      intro hv0
      apply hu
      funext a i
      have h1 := congrFun (congrFun hv0 a) i
      rw [hP] at h1
      cases kmul_eq_zero h1 with
      | inl h => exact absurd h hcinv_ne
      | inr h => exact h
  · rintro (⟨hu, hv, c, hc_ne, hq⟩ | ⟨hu, hv, c, hc_ne, hp⟩)
    · -- Case 1: u.1 = 0, v.1 = 0, v.2 = c • u.2
      let C : Fin 1 → Fin 1 → K := fun _ _ => c
      let Cinv : Fin 1 → Fin 1 → K := fun _ _ => KField.inv c
      have hL : ∀ a b : Fin 1, finSum 1 (fun d => Cinv a d *ₖ C d b) =
          if a = b then KField.one else KField.zero := by
        intro a b
        have hab : a = b := Fin.ext (by omega)
        subst hab
        simp [finSum, C, Cinv, KField.zero_add, kinv_mul_cancel hc_ne]
      have hR : ∀ a b : Fin 1, finSum 1 (fun d => C a d *ₖ Cinv d b) =
          if a = b then KField.one else KField.zero := by
        intro a b
        have hab : a = b := Fin.ext (by omega)
        subst hab
        simp [finSum, C, Cinv, KField.zero_add, KField.mul_inv_cancel c hc_ne]
      refine ⟨autDiag C Cinv hL hR, ?_⟩
      apply Prod.ext
      · funext a i; dsimp only [autDiag]; rw [finSum_one, hu, hv, kmul_zero]
      · funext a j; dsimp only [autDiag, C]; rw [finSum_one, hq]
        have ha : a = z0 := Fin.ext (by omega)
        rw [ha]
    · -- Case 2: u.1 ≠ 0, v.1 = c • u.1
      let C : Fin 1 → Fin 1 → K := fun _ _ => KField.inv c
      let Cinv : Fin 1 → Fin 1 → K := fun _ _ => c
      have hL : ∀ a b : Fin 1, finSum 1 (fun d => Cinv a d *ₖ C d b) =
          if a = b then KField.one else KField.zero := by
        intro a b
        have hab : a = b := Fin.ext (by omega)
        subst hab
        simp [finSum, C, Cinv, KField.zero_add, KField.mul_inv_cancel c hc_ne]
      have hR : ∀ a b : Fin 1, finSum 1 (fun d => C a d *ₖ Cinv d b) =
          if a = b then KField.one else KField.zero := by
        intro a b
        have hab : a = b := Fin.ext (by omega)
        subst hab
        simp [finSum, C, Cinv, KField.zero_add, kinv_mul_cancel hc_ne]
      let φ1 := autDiag (k := k) C Cinv hL hR
      have hv_nz : ∃ a i, v.1 a i ≠ KField.zero := by
        apply Classical.byContradiction
        intro h; apply hv; funext a i
        apply Classical.byContradiction
        intro hne; exact h ⟨a, i, hne⟩
      let target : Fin 1 → Fin (k + 1) → K :=
        fun a j => v.2 a j -ₖ (φ1.toFun u).2 a j
      rcases hankel_surjective v.1 hv_nz target with ⟨H, hsym, hH⟩
      let φ2 := autHankelShear (m := 1) (k := k) H hsym
      refine ⟨φ2.comp φ1, ?_⟩
      have hp1 : (φ1.toFun u).1 = v.1 := by
        funext a i; dsimp only [φ1, autDiag, Cinv]; rw [finSum_one, hp]
        have ha : a = z0 := Fin.ext (by omega)
        rw [ha]
      apply Prod.ext
      · exact hp1
      · funext a j
        change (φ1.toFun u).2 a j +ₖ hankelApply H (φ1.toFun u).1 a j = v.2 a j
        rw [hp1, hH]
        dsimp [target]
        rw [KField.add_comm, ksub_add_cancel]

/-- Exact classification of ALL `Aut(K(k), J)`-invariant subspaces of `K(k)` (`k ≥ 1`):
    A subspace `U ⊆ K(k)` is `Aut(K(k), J)`-invariant IF AND ONLY IF `U ⊆ Q` or `Q ⊆ U`! -/
theorem kronecker_single_invariant_subspace_iff (hk : k ≥ 1) (U : KVec K 1 k → Prop) :
    IsAutInvariant (kroneckerPencil K 1 k) U ↔
    IsSubspace K (KVec K 1 k) U ∧
      ((∀ u, U u → u.1 = fun _ _ => KField.zero) ∨
       (∀ q, U (fun _ _ => KField.zero, q))) := by
  constructor
  · rintro ⟨hsub, hinv⟩
    refine ⟨hsub, ?_⟩
    by_cases hQ : ∀ u, U u → u.1 = fun _ _ => KField.zero
    · exact Or.inl hQ
    · right
      have hex : ∃ u, U u ∧ u.1 ≠ fun _ _ => KField.zero := by
        apply Classical.byContradiction; intro h
        apply hQ; intro u hu
        apply Classical.byContradiction; intro hne
        exact h ⟨u, hu, hne⟩
      rcases hex with ⟨u, hu, hu1⟩
      intro q
      -- Map u = (u.1, u.2) to (u.1, u.2 + q) using orbit theorem, then subtract u!
      have horb : InSameOrbit (kroneckerPencil K 1 k) u
          (u.1, fun a j => u.2 a j +ₖ q a j) := by
        rw [kronecker_single_orbit_iff hk]
        right
        refine ⟨hu1, hu1, KField.one, KField.zero_ne_one.symm, ?_⟩
        funext a i; exact (KField.one_mul _).symm
      rcases horb with ⟨φ, hφ⟩
      have hmem : U (u.1, fun a j => u.2 a j +ₖ q a j) := by
        rw [← hφ]; exact hinv φ u hu
      have hneg : U (kvsmul (⊝(KField.one : K)) u) := hsub.smul_mem _ u hu
      have hsum := hsub.add_mem _ _ hmem hneg
      have heq : kvadd (u.1, fun a j => u.2 a j +ₖ q a j) (kvsmul (⊝(KField.one : K)) u) =
          (fun _ _ => KField.zero, q) := by
        apply Prod.ext
        · funext a i; simp [kvadd, kvsmul, kneg_mul, KField.one_mul, kadd_right_neg]
        · funext a j
          change (u.2 a j +ₖ q a j) +ₖ ((⊝(KField.one : K)) *ₖ u.2 a j) = q a j
          rw [kneg_mul, KField.one_mul, KField.add_comm (u.2 a j) (q a j),
              KField.add_assoc, kadd_right_neg, kadd_zero]
      rw [← heq]; exact hsum
  · rintro ⟨hsub, hcase⟩
    refine ⟨hsub, fun φ u hu => ?_⟩
    cases hcase with
    | inl hQ =>
      have hu1 := hQ u hu
      have horb : InSameOrbit (kroneckerPencil K 1 k) u (φ.toFun u) := ⟨φ, rfl⟩
      rw [kronecker_single_orbit_iff hk] at horb
      rcases horb with ⟨_, hv1, c, _, hv2⟩ | ⟨hne, _, _⟩
      · have hveq : φ.toFun u = kvsmul c u := by
          apply Prod.ext
          · funext a i; dsimp only [kvsmul]; rw [hv1, hu1, kmul_zero]
          · exact hv2
        rw [hveq]; exact hsub.smul_mem c u hu
      · exact absurd hu1 hne
    | inr hsup =>
      let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
      let cinv : K := autQMat φ.symm z0 z0
      have hP : (φ.toFun u).1 = fun a i => cinv *ₖ u.1 a i := by
        funext a i
        have ha : a = z0 := Fin.ext (by omega)
        subst ha
        have h := aut_map_P_component φ u z0 i
        rw [finSum_one] at h
        exact h
      have hdiff : φ.toFun u = kvadd (kvsmul cinv u)
          (fun _ _ => KField.zero, fun a j => (φ.toFun u).2 a j -ₖ (cinv *ₖ u.2 a j)) := by
        apply Prod.ext
        · funext a i; simp [kvadd, kvsmul, hP, kadd_zero]
        · funext a j
          change (φ.toFun u).2 a j = (cinv *ₖ u.2 a j) +ₖ ((φ.toFun u).2 a j -ₖ (cinv *ₖ u.2 a j))
          rw [KField.add_comm, ksub_add_cancel]
      rw [hdiff]
      exact hsub.add_mem _ _ (hsub.smul_mem cinv u hu) (hsup _)

/-- Complete orbit characterization for arbitrary uniform Kronecker spaces `K(k)^⊕m` (`m ≥ 1`, `k ≥ 1`):
    Two vectors `(p, q)` and `(p', q')` lie in the same `Aut(K(k)^⊕m, J)`-orbit iff:
    - either `p = 0, p' = 0`, and `q' = C • q` for some `C ∈ GL_m(K)` (same row space in `K^{k+1}`),
    - or `p ≠ 0, p' ≠ 0`, and `p' = Cinvᵀ • p` for some `C ∈ GL_m(K)` (same row space in `K^k`),
      completely independent of `q` and `q'`. -/
theorem kronecker_multi_orbit_iff (u v : KVec K m k) :
    InSameOrbit (kroneckerPencil K m k) u v ↔
    ((u.1 = (fun _ _ => KField.zero) ∧ v.1 = (fun _ _ => KField.zero) ∧
      ∃ (C Cinv : Fin m → Fin m → K),
        (∀ a c, finSum m (fun b => Cinv a b *ₖ C b c) = if a = c then KField.one else KField.zero) ∧
        (∀ a c, finSum m (fun b => C a b *ₖ Cinv b c) = if a = c then KField.one else KField.zero) ∧
        v.2 = fun b j => finSum m (fun a => C b a *ₖ u.2 a j)) ∨
     (u.1 ≠ (fun _ _ => KField.zero) ∧ v.1 ≠ (fun _ _ => KField.zero) ∧
      ∃ (C Cinv : Fin m → Fin m → K),
        (∀ a c, finSum m (fun b => Cinv a b *ₖ C b c) = if a = c then KField.one else KField.zero) ∧
        (∀ a c, finSum m (fun b => C a b *ₖ Cinv b c) = if a = c then KField.one else KField.zero) ∧
        v.1 = fun b i => finSum m (fun a => Cinv a b *ₖ u.1 a i))) := by
  constructor
  · rintro ⟨φ, rfl⟩
    let C := autQMat φ
    let Cinv := autQMat φ.symm
    have hL : ∀ a c, finSum m (fun b => Cinv a b *ₖ C b c) =
        if a = c then KField.one else KField.zero := autQMat_symm_mul φ
    have hR : ∀ a c, finSum m (fun b => C a b *ₖ Cinv b c) =
        if a = c then KField.one else KField.zero := autQMat_mul_symm φ
    have hP : (φ.toFun u).1 = fun b i => finSum m (fun a => Cinv a b *ₖ u.1 a i) := by
      funext b i; exact aut_map_P_component φ u b i
    by_cases hu : u.1 = (fun _ _ => KField.zero)
    · left
      refine ⟨hu, ?_, C, Cinv, hL, hR, ?_⟩
      · rw [hP, hu]; funext b i; apply finSum_eq_zero; intro a; exact kmul_zero _
      · have hu_eq : u = (fun _ _ => KField.zero, u.2) := Prod.ext hu rfl
        rw [hu_eq, aut_map_Q_vector]
    · right
      refine ⟨hu, ?_, C, Cinv, hL, hR, hP⟩
      intro hv0
      apply hu
      have hback : u = φ.symm.toFun (φ.toFun u) := (φ.left_inv u).symm
      funext b i
      have h1 := congrArg (fun w => w.1 b i) hback
      rw [h1, aut_map_P_component φ.symm (φ.toFun u) b i, hv0]
      apply finSum_eq_zero; intro a; exact kmul_zero _
  · rintro (⟨hu, hv, C, Cinv, hL, hR, hq⟩ | ⟨hu, hv, C, Cinv, hL, hR, hp⟩)
    · refine ⟨autDiag C Cinv hL hR, ?_⟩
      apply Prod.ext
      · funext b i; dsimp only [autDiag]; rw [hu, hv]; apply finSum_eq_zero; intro a; exact kmul_zero _
      · exact hq.symm
    · let φ1 := autDiag (k := k) C Cinv hL hR
      have hv_nz : ∃ a i, v.1 a i ≠ KField.zero := by
        apply Classical.byContradiction
        intro h; apply hv; funext a i
        apply Classical.byContradiction
        intro hne; exact h ⟨a, i, hne⟩
      let target : Fin m → Fin (k + 1) → K := fun a j => v.2 a j -ₖ (φ1.toFun u).2 a j
      rcases hankel_surjective v.1 hv_nz target with ⟨H, hsym, hH⟩
      let φ2 := autHankelShear (m := m) (k := k) H hsym
      refine ⟨φ2.comp φ1, ?_⟩
      have hp1 : (φ1.toFun u).1 = v.1 := hp.symm
      apply Prod.ext
      · exact hp1
      · funext a j
        change (φ1.toFun u).2 a j +ₖ hankelApply H (φ1.toFun u).1 a j = v.2 a j
        rw [hp1, hH]
        dsimp [target]
        rw [KField.add_comm, ksub_add_cancel]

end KroneckerSpace
end Kronecker

/-! ## Section 4: Pure Jordan Bi-Poisson Spaces (Single and Multi-Eigenvalue) -/

namespace Jordan

/-- Vector space of a single-eigenvalue Jordan pencil with `r` Jordan blocks of sizes `ks b`.
    `side = false` is the `W`-side (`e_{b, j}`), `side = true` is the `W^*`-side (`f_{b, j}`). -/
abbrev JVec (K : Type) {r : Nat} (ks : Fin r → Nat) : Type :=
  (b : Fin r) → Bool → Fin (ks b) → K

section SingleJordan
variable {K : Type} [KField K] {r : Nat} {ks : Fin r → Nat}

def jvzero : JVec K ks := fun _ _ _ => KField.zero
def jvadd (u v : JVec K ks) : JVec K ks := fun b s j => u b s j +ₖ v b s j
def jvsmul (c : K) (u : JVec K ks) : JVec K ks := fun b s j => c *ₖ u b s j

instance instJVecSpace : KVecSpace K (JVec K ks) where
  vzero := jvzero
  vadd := jvadd
  vsmul := jvsmul
  vadd_assoc := fun _ _ _ => by funext b s j; exact KField.add_assoc _ _ _
  vadd_comm := fun _ _ => by funext b s j; exact KField.add_comm _ _
  vzero_add := fun _ => by funext b s j; exact KField.zero_add _
  one_vsmul := fun _ => by funext b s j; exact KField.one_mul _
  vsmul_assoc := fun _ _ _ => by funext b s j; exact (KField.mul_assoc _ _ _).symm
  vsmul_add := fun _ _ _ => by funext b s j; exact KField.left_distrib _ _ _
  add_vsmul := fun _ _ _ => by funext b s j; exact kright_distrib _ _ _
  zero_vsmul := fun _ => by funext b s j; exact kzero_mul _

/-- Nilpotent shift operator `N` on `JVec K ks`: shifts each Jordan chain up by 1. -/
def jN (u : JVec K ks) : JVec K ks :=
  fun b s j => if h : j.val > 0 then u b s ⟨j.val - 1, by omega⟩ else KField.zero

def jNIter : Nat → JVec K ks → JVec K ks
  | 0, u => u
  | d + 1, u => jN (jNIter d u)

theorem jN_add (u v : JVec K ks) : jN (jvadd u v) = jvadd (jN u) (jN v) := by
  funext b s j; unfold jN jvadd
  by_cases h : j.val > 0
  · simp [h]
  · simp [h, KField.zero_add]

theorem jN_smul (c : K) (u : JVec K ks) : jN (jvsmul c u) = jvsmul c (jN u) := by
  funext b s j; unfold jN jvsmul
  by_cases h : j.val > 0
  · simp [h]
  · simp [h, kmul_zero]

theorem jNIter_eq (d : Nat) (u : JVec K ks) (b : Fin r) (s : Bool) (j : Fin (ks b)) :
    jNIter d u b s j = if h : d ≤ j.val then u b s ⟨j.val - d, by omega⟩ else KField.zero := by
  induction d generalizing j with
  | zero => simp [jNIter]
  | succ d ih =>
    unfold jNIter jN
    by_cases hj : j.val > 0
    · simp only [hj, ↓reduceDIte]
      rw [ih ⟨j.val - 1, by omega⟩]
      by_cases hd : d + 1 ≤ j.val
      · have hd1 : d ≤ j.val - 1 := by omega
        simp only [hd, hd1, ↓reduceDIte]
        congr 1; apply Fin.ext; simp; omega
      · have hd1 : ¬ (d ≤ j.val - 1) := by omega
        simp only [hd, hd1, ↓reduceDIte]
    · have hd : ¬ (d + 1 ≤ j.val) := by omega
      simp only [hj, hd, ↓reduceDIte]

/-- Canonical symplectic form `A` on `JVec K ks`:
    `A(u, v) = ∑_b ∑_j (u_{b,false,j} * v_{b,true,rev j} - u_{b,true,rev j} * v_{b,false,j})`. -/
def jFormA (u v : JVec K ks) : K :=
  finSum r (fun b => finSum (ks b) (fun j =>
    (u b false j *ₖ v b true (revFin j)) -ₖ (u b true (revFin j) *ₖ v b false j)))

theorem jFormA_add_left (u v w : JVec K ks) :
    jFormA (jvadd u v) w = jFormA u w +ₖ jFormA v w := by
  unfold jFormA jvadd
  rw [← finSum_add]; apply finSum_congr; intro b
  rw [← finSum_add]; apply finSum_congr; intro j
  rw [kright_distrib, kright_distrib, kneg_add]
  calc (u b false j *ₖ w b true (revFin j) +ₖ v b false j *ₖ w b true (revFin j)) +ₖ
        (⊝(u b true (revFin j) *ₖ w b false j) +ₖ ⊝(v b true (revFin j) *ₖ w b false j))
      = u b false j *ₖ w b true (revFin j) +ₖ
        (v b false j *ₖ w b true (revFin j) +ₖ
        (⊝(u b true (revFin j) *ₖ w b false j) +ₖ ⊝(v b true (revFin j) *ₖ w b false j))) :=
        KField.add_assoc _ _ _
    _ = u b false j *ₖ w b true (revFin j) +ₖ
        (⊝(u b true (revFin j) *ₖ w b false j) +ₖ
        (v b false j *ₖ w b true (revFin j) +ₖ ⊝(v b true (revFin j) *ₖ w b false j))) := by
        rw [← KField.add_assoc (v b false j *ₖ w b true (revFin j)) (⊝(u b true (revFin j) *ₖ w b false j)),
            KField.add_comm (v b false j *ₖ w b true (revFin j)) (⊝(u b true (revFin j) *ₖ w b false j)),
            KField.add_assoc]
    _ = ((u b false j *ₖ w b true (revFin j)) -ₖ (u b true (revFin j) *ₖ w b false j)) +ₖ
        ((v b false j *ₖ w b true (revFin j)) -ₖ (v b true (revFin j) *ₖ w b false j)) :=
        (KField.add_assoc _ _ _).symm

theorem jFormA_smul_left (c : K) (u v : JVec K ks) :
    jFormA (jvsmul c u) v = c *ₖ jFormA u v := by
  unfold jFormA jvsmul
  rw [← finSum_mul_left]; apply finSum_congr; intro b
  rw [← finSum_mul_left]; apply finSum_congr; intro j
  rw [kmul_sub, KField.mul_assoc, KField.mul_assoc]

theorem jFormA_skew (u v : JVec K ks) : jFormA u v = ⊝(jFormA v u) := by
  unfold jFormA
  rw [← finSum_neg]; apply finSum_congr; intro b
  rw [← finSum_neg]; apply finSum_congr; intro j
  rw [kneg_sub, KField.mul_comm (v b true (revFin j)), KField.mul_comm (v b false j)]

/-- Helper: shifting index by 1 in a pairing `∑_j f(j-1) * g(rev j) = ∑_j f(j) * g(rev j - 1)`. -/
theorem finSum_shift_rev (n : Nat) (f g : Fin n → K) :
    finSum n (fun j => (if h : j.val > 0 then f ⟨j.val - 1, by omega⟩ else KField.zero) *ₖ g (revFin j)) =
    finSum n (fun j => f j *ₖ (if h : (revFin j).val > 0 then g ⟨(revFin j).val - 1, by omega⟩ else KField.zero)) := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [finSum_succ_first]
    simp only [Nat.lt_irrefl, ↓reduceDIte, kzero_mul, KField.zero_add]
    change finSum m (fun i =>
        (if h : i.succ.val > 0 then f ⟨i.succ.val - 1, by omega⟩ else KField.zero) *ₖ g (revFin i.succ)) =
      finSum m (fun i => f i.castSucc *ₖ
        (if h : (revFin i.castSucc).val > 0 then g ⟨(revFin i.castSucc).val - 1, by omega⟩ else KField.zero)) +ₖ
      (f (Fin.last m) *ₖ
        (if h : (revFin (Fin.last m)).val > 0 then g ⟨(revFin (Fin.last m)).val - 1, by omega⟩ else KField.zero))
    have hlast : ¬ ((revFin (Fin.last m)).val > 0) := by simp [revFin, Fin.last]
    simp only [hlast, ↓reduceDIte, kmul_zero, kadd_zero]
    apply finSum_congr; intro i
    have hi1 : i.succ.val > 0 := by simp [Fin.succ]
    have hi2 : (revFin i.castSucc).val > 0 := by simp [revFin]; omega
    simp only [hi1, hi2, ↓reduceDIte]
    have hf : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp [Fin.succ])
    have hg : revFin i.succ = ⟨(revFin i.castSucc).val - 1, by omega⟩ := Fin.ext (by simp [revFin, Fin.succ]; omega)
    rw [hf, hg]

/-- `jN` is `jFormA`-self-adjoint: `A(Nu, v) = A(u, Nv)`. -/
theorem jFormA_jN_selfAdj (u v : JVec K ks) : jFormA (jN u) v = jFormA u (jN v) := by
  unfold jFormA jN
  apply finSum_congr; intro b
  rw [finSum_sub, finSum_sub]
  congr 1
  · exact finSum_shift_rev (ks b) (fun j => u b false j) (fun j => v b true j)
  · congr 1
    have h1 := finSum_shift_rev (ks b) (fun j => v b false j) (fun j => u b true j)
    have hL : finSum (ks b) (fun j =>
        (if h : (revFin j).val > 0 then u b true ⟨(revFin j).val - 1, by omega⟩ else KField.zero) *ₖ v b false j) =
        finSum (ks b) (fun j =>
        v b false j *ₖ (if h : (revFin j).val > 0 then u b true ⟨(revFin j).val - 1, by omega⟩ else KField.zero)) := by
      apply finSum_congr; intro j; exact KField.mul_comm _ _
    have hR : finSum (ks b) (fun j =>
        u b true (revFin j) *ₖ (if h : j.val > 0 then v b false ⟨j.val - 1, by omega⟩ else KField.zero)) =
        finSum (ks b) (fun j =>
        (if h : j.val > 0 then v b false ⟨j.val - 1, by omega⟩ else KField.zero) *ₖ u b true (revFin j)) := by
      apply finSum_congr; intro j; exact KField.mul_comm _ _
    rw [hL, hR, h1]

/-- Second form `B_μ(u, v) = μ * A(u, v) + A(N u, v)` of a single-eigenvalue Jordan pencil. -/
def jFormB (μ : K) (u v : JVec K ks) : K :=
  (μ *ₖ jFormA u v) +ₖ jFormA (jN u) v

/-- The canonical single-eigenvalue Jordan bi-Poisson pencil with eigenvalue `μ` and block sizes `ks`. -/
def jordanPencil (K : Type) [KField K] {r : Nat} (ks : Fin r → Nat) (μ : K) :
    BiPoissonPencil K (JVec K ks) where
  A := jFormA
  B := jFormB μ
  A_add_left := jFormA_add_left
  A_smul_left := jFormA_smul_left
  A_skew := jFormA_skew
  B_add_left := fun u v w => by
    change jFormB μ (jvadd u v) w = jFormB μ u w +ₖ jFormB μ v w
    unfold jFormB
    rw [jFormA_add_left, KField.left_distrib, jN_add, jFormA_add_left]
    calc (μ *ₖ jFormA u w +ₖ μ *ₖ jFormA v w) +ₖ (jFormA (jN u) w +ₖ jFormA (jN v) w)
        = μ *ₖ jFormA u w +ₖ (μ *ₖ jFormA v w +ₖ (jFormA (jN u) w +ₖ jFormA (jN v) w)) :=
          KField.add_assoc _ _ _
      _ = μ *ₖ jFormA u w +ₖ (jFormA (jN u) w +ₖ (μ *ₖ jFormA v w +ₖ jFormA (jN v) w)) := by
          rw [← KField.add_assoc (μ *ₖ jFormA v w) (jFormA (jN u) w),
              KField.add_comm (μ *ₖ jFormA v w) (jFormA (jN u) w), KField.add_assoc]
      _ = (μ *ₖ jFormA u w +ₖ jFormA (jN u) w) +ₖ (μ *ₖ jFormA v w +ₖ jFormA (jN v) w) :=
          (KField.add_assoc _ _ _).symm
  B_smul_left := fun c u v => by
    change jFormB μ (jvsmul c u) v = c *ₖ jFormB μ u v
    unfold jFormB
    rw [jFormA_smul_left, jN_smul, jFormA_smul_left, KField.left_distrib,
        ← KField.mul_assoc, KField.mul_comm μ c, KField.mul_assoc]
  B_skew := fun u v => by
    unfold jFormB
    rw [kneg_add, jFormA_skew u v, kmul_neg, jFormA_skew (jN u) v, jFormA_jN_selfAdj v u]

/-- Basis vector `je b s j` in `JVec K ks`. -/
def je (b : Fin r) (s : Bool) (j : Fin (ks b)) : JVec K ks :=
  fun b' s' j' => if h : b' = b then
    if s' = s ∧ j'.val = j.val then KField.one else KField.zero
  else KField.zero

theorem jFormA_je_true (u : JVec K ks) (b : Fin r) (j : Fin (ks b)) :
    jFormA u (je b true (revFin j)) = u b false j := by
  unfold jFormA je
  have h1 : ∀ b', finSum (ks b') (fun l =>
      (u b' false l *ₖ (if h : b' = b then if true = true ∧ (revFin l).val = (revFin j).val then KField.one else KField.zero else KField.zero)) -ₖ
      (u b' true (revFin l) *ₖ (if h : b' = b then if false = true ∧ l.val = (revFin j).val then KField.one else KField.zero else KField.zero))) =
      if b' = b then u b false j else KField.zero := by
    intro b'
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceDIte, ↓reduceIte, true_and, Bool.false_eq_true, false_and, kmul_zero, kneg_zero, kadd_zero]
      have h2 : finSum (ks b') (fun l =>
          u b' false l *ₖ (if (revFin l).val = (revFin j).val then KField.one else KField.zero)) =
          finSum (ks b') (fun l => if l = j then u b' false j else KField.zero) := by
        apply finSum_congr; intro l
        have hiff : (revFin l).val = (revFin j).val ↔ l = j := by
          constructor
          · intro h; exact Fin.ext (by simp [revFin] at h; omega)
          · intro h; rw [h]
        by_cases hlj : l = j
        · subst hlj; simp [kmul_one]
        · simp [show (revFin l).val ≠ (revFin j).val from fun h => hlj (hiff.mp h), hlj, kmul_zero]
      rw [h2, finSum_single]
    · simp only [hbb, ↓reduceDIte, ↓reduceIte]
      apply finSum_eq_zero; intro l; simp [kmul_zero, kneg_zero, kadd_zero]
  rw [finSum_congr h1, finSum_single]

theorem jFormA_je_false (u : JVec K ks) (b : Fin r) (j : Fin (ks b)) :
    jFormA u (je b false (revFin j)) = ⊝(u b true j) := by
  unfold jFormA je
  have h1 : ∀ b', finSum (ks b') (fun l =>
      (u b' false l *ₖ (if h : b' = b then if true = false ∧ (revFin l).val = (revFin j).val then KField.one else KField.zero else KField.zero)) -ₖ
      (u b' true (revFin l) *ₖ (if h : b' = b then if false = false ∧ l.val = (revFin j).val then KField.one else KField.zero else KField.zero))) =
      if b' = b then ⊝(u b true j) else KField.zero := by
    intro b'
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceDIte, ↓reduceIte, true_and, Bool.true_eq_false, false_and, kmul_zero, KField.zero_add]
      have h2 : finSum (ks b') (fun l =>
          ⊝(u b' true (revFin l) *ₖ (if l.val = (revFin j).val then KField.one else KField.zero))) =
          finSum (ks b') (fun l => if l = revFin j then ⊝(u b' true j) else KField.zero) := by
        apply finSum_congr; intro l
        by_cases hlj : l = revFin j
        · subst hlj; simp [revFin_revFin, kmul_one]
        · have hne : l.val ≠ (revFin j).val := fun h => hlj (Fin.ext h)
          simp [hne, hlj, kmul_zero, kneg_zero]
      rw [h2, finSum_single]
    · simp only [hbb, ↓reduceDIte, ↓reduceIte]
      apply finSum_eq_zero; intro l; simp [kmul_zero, kneg_zero, kadd_zero]
  rw [finSum_congr h1, finSum_single]

/-- Non-degeneracy of `jFormA`: if `A(u, w) = 0` for all `w`, then `u = 0`. -/
theorem jFormA_nondeg (u : JVec K ks) (h : ∀ w, jFormA u w = KField.zero) :
    u = jvzero := by
  funext b s j
  cases s with
  | false =>
    have h1 := h (je b true (revFin j))
    rw [jFormA_je_true] at h1; exact h1
  | true =>
    have h1 := h (je b false (revFin j))
    rw [jFormA_je_false, kneg_eq_zero_iff] at h1; exact h1

theorem jFormA_eq_of_forall {u v : JVec K ks} (h : ∀ w, jFormA u w = jFormA v w) : u = v := by
  have hsub : jvadd u (jvsmul (⊝(KField.one : K)) v) = jvzero := by
    apply jFormA_nondeg; intro w
    rw [jFormA_add_left, jFormA_smul_left, kneg_mul, KField.one_mul, h w, kadd_right_neg]
  funext b s j
  have h1 := congrFun (congrFun (congrFun hsub b) s) j
  change u b s j +ₖ ((⊝(KField.one : K)) *ₖ v b s j) = KField.zero at h1
  rw [kneg_mul, KField.one_mul, ksub_eq_zero_iff] at h1
  exact h1

/-- Every `φ ∈ Aut(V_J(μ), J)` commutes with the nilpotent operator `N`! -/
theorem jordan_aut_comm_N {μ : K} (φ : AutPencil (jordanPencil K ks μ)) (u : JVec K ks) :
    φ.toFun (jN u) = jN (φ.toFun u) := by
  apply jFormA_eq_of_forall; intro w
  have hA := φ.preserves_A (jN u) (φ.invFun w)
  have hB := φ.preserves_B u (φ.invFun w)
  have hA0 := φ.preserves_A u (φ.invFun w)
  rw [φ.right_inv] at hA hB hA0
  change jFormA (φ.toFun (jN u)) w = jFormA (jN u) (φ.invFun w) at hA
  change (μ *ₖ jFormA (φ.toFun u) w) +ₖ jFormA (jN (φ.toFun u)) w =
         (μ *ₖ jFormA u (φ.invFun w)) +ₖ jFormA (jN u) (φ.invFun w) at hB
  change jFormA (φ.toFun u) w = jFormA u (φ.invFun w) at hA0
  rw [hA0] at hB
  have hcancel := kadd_left_cancel hB
  rw [hA, hcancel]

theorem jordan_aut_comm_NIter {μ : K} (φ : AutPencil (jordanPencil K ks μ)) (d : Nat) (u : JVec K ks) :
    φ.toFun (jNIter d u) = jNIter d (φ.toFun u) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [jNIter, jordan_aut_comm_N, ih]

/-- Convenient builder: any linear bijection preserving `jFormA` and commuting with `jN`
    belongs to `AutPencil (jordanPencil K ks μ)`! -/
def mkJordanAut (μ : K) (f finv : JVec K ks → JVec K ks)
    (hL : ∀ u, finv (f u) = u) (hR : ∀ u, f (finv u) = u)
    (hadd : ∀ u v, f (jvadd u v) = jvadd (f u) (f v))
    (hsmul : ∀ c u, f (jvsmul c u) = jvsmul c (f u))
    (hA : ∀ u v, jFormA (f u) (f v) = jFormA u v)
    (hN : ∀ u, f (jN u) = jN (f u)) :
    AutPencil (jordanPencil K ks μ) where
  toFun := f
  invFun := finv
  left_inv := hL
  right_inv := hR
  map_add := hadd
  map_smul := hsmul
  preserves_A := hA
  preserves_B := fun u v => by
    change (μ *ₖ jFormA (f u) (f v)) +ₖ jFormA (jN (f u)) (f v) =
           (μ *ₖ jFormA u v) +ₖ jFormA (jN u) v
    rw [hA, ← hN, hA]

/-! ### Explicit `Aut(V_J(μ), J)` Generators -/

/-- 1. Blockwise symplectic swap on block `b₀`: `(x, y) ↦ (y, -x)`. -/
def jAutSwap (μ : K) (b₀ : Fin r) : AutPencil (jordanPencil K ks μ) :=
  mkJordanAut μ
    (fun u b s j => if b = b₀ then (if s then ⊝(u b false j) else u b true j) else u b s j)
    (fun u b s j => if b = b₀ then (if s then u b false j else ⊝(u b true j)) else u b s j)
    (fun u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s <;> simp [kneg_neg]
      · simp [hb])
    (fun u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s <;> simp [kneg_neg]
      · simp [hb])
    (fun u v => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s <;> simp [jvadd, kneg_add]
      · simp [hb, jvadd])
    (fun c u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s <;> simp [jvsmul, kmul_neg]
      · simp [hb, jvsmul])
    (fun u v => by
      unfold jFormA; apply finSum_congr; intro b
      by_cases hb : b = b₀
      · subst hb; simp only [↓reduceIte, Bool.false_eq_true]
        rw [← finSum_rev (ks b) (fun j =>
          (u b true j *ₖ (⊝(v b false (revFin j)))) -ₖ ((⊝(u b false (revFin j))) *ₖ v b true j))]
        apply finSum_congr; intro j
        rw [revFin_revFin, kmul_neg, kneg_mul, kneg_neg, KField.add_comm]
      · simp only [hb, ↓reduceIte])
    (fun u => by
      funext b s j; unfold jN
      by_cases hb : b = b₀
      · subst hb; cases s <;> by_cases hj : j.val > 0 <;> simp [hj, kneg_zero]
      · simp [hb])

/-- Polynomial convolution `(p * x)_j = ∑_{s ≤ j} p_{j - s} * x_s` on a single block `Fin n`. -/
def polyConv {n : Nat} (p x : Fin n → K) (j : Fin n) : K :=
  finSum n (fun s => if h : s.val ≤ j.val then p ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero)

theorem polyConv_add {n : Nat} (p x y : Fin n → K) (j : Fin n) :
    polyConv p (fun s => x s +ₖ y s) j = polyConv p x j +ₖ polyConv p y j := by
  unfold polyConv
  rw [← finSum_add]; apply finSum_congr; intro s
  by_cases h : s.val ≤ j.val
  · simp [h, KField.left_distrib]
  · simp [h, KField.zero_add]

theorem polyConv_smul {n : Nat} (p : Fin n → K) (c : K) (x : Fin n → K) (j : Fin n) :
    polyConv p (fun s => c *ₖ x s) j = c *ₖ polyConv p x j := by
  unfold polyConv
  rw [← finSum_mul_left]; apply finSum_congr; intro s
  by_cases h : s.val ≤ j.val
  · simp only [h, ↓reduceDIte]
    rw [← KField.mul_assoc, KField.mul_comm _ c, KField.mul_assoc]
  · simp [h, kmul_zero]

theorem polyConv_comm_shift {n : Nat} (p x : Fin n → K) (j : Fin n) :
    polyConv p (fun s => if h : s.val > 0 then x ⟨s.val - 1, by omega⟩ else KField.zero) j =
    if h : j.val > 0 then polyConv p x ⟨j.val - 1, by omega⟩ else KField.zero := by
  unfold polyConv
  by_cases hj : j.val > 0
  · simp only [hj, ↓reduceDIte]
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      rw [finSum_succ_first]
      simp only [Nat.zero_le, Nat.lt_irrefl, ↓reduceDIte, kmul_zero, KField.zero_add]
      change finSum m (fun i =>
          if h : i.succ.val ≤ j.val then p ⟨j.val - i.succ.val, by omega⟩ *ₖ
            (if h2 : i.succ.val > 0 then x ⟨i.succ.val - 1, by omega⟩ else KField.zero)
          else KField.zero) =
        finSum m (fun i =>
          if h : i.castSucc.val ≤ j.val - 1 then p ⟨j.val - 1 - i.castSucc.val, by omega⟩ *ₖ x i.castSucc
          else KField.zero) +ₖ
        (if h : (Fin.last m).val ≤ j.val - 1 then p ⟨j.val - 1 - (Fin.last m).val, by omega⟩ *ₖ x (Fin.last m)
         else KField.zero)
      have hlast : ¬ ((Fin.last m).val ≤ j.val - 1) := by simp [Fin.last]; omega
      simp only [hlast, ↓reduceDIte, kadd_zero]
      apply finSum_congr; intro i
      have hi_pos : i.succ.val > 0 := by simp [Fin.succ]
      by_cases hle : i.succ.val ≤ j.val
      · have hle' : i.castSucc.val ≤ j.val - 1 := by simp [Fin.succ, Fin.castSucc] at hle ⊢; omega
        simp only [hle, hle', hi_pos, ↓reduceDIte]
        have hp : (⟨j.val - i.succ.val, by omega⟩ : Fin (m + 1)) = ⟨j.val - 1 - i.castSucc.val, by omega⟩ :=
          Fin.ext (by simp [Fin.succ, Fin.castSucc]; omega)
        have hx : (⟨i.succ.val - 1, by omega⟩ : Fin (m + 1)) = i.castSucc :=
          Fin.ext (by simp [Fin.succ, Fin.castSucc])
        rw [hp, hx]
      · have hle' : ¬ (i.castSucc.val ≤ j.val - 1) := by simp [Fin.succ, Fin.castSucc] at hle ⊢; omega
        simp only [hle, hle', ↓reduceDIte]
  · simp only [hj, ↓reduceDIte]
    apply finSum_eq_zero; intro s
    by_cases hle : s.val ≤ j.val
    · have hs0 : ¬ (s.val > 0) := by omega
      simp [hle, hs0, kmul_zero]
    · simp [hle]

/-- `polyConv p` is self-adjoint with respect to the `revFin` pairing! -/
theorem polyConv_selfAdj {n : Nat} (p x y : Fin n → K) :
    finSum n (fun j => polyConv p x j *ₖ y (revFin j)) =
    finSum n (fun j => x j *ₖ polyConv p y (revFin j)) := by
  unfold polyConv
  calc finSum n (fun j => finSum n (fun s =>
          if h : s.val ≤ j.val then p ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) *ₖ y (revFin j))
      = finSum n (fun j => finSum n (fun s =>
          (if h : s.val ≤ j.val then p ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) *ₖ y (revFin j))) := by
          apply finSum_congr; intro j; rw [← finSum_mul_right]
    _ = finSum n (fun s => finSum n (fun j =>
          (if h : s.val ≤ j.val then p ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) *ₖ y (revFin j))) :=
          finSum_swap n n _
    _ = finSum n (fun s => x s *ₖ finSum n (fun t =>
          if h : t.val ≤ (revFin s).val then p ⟨(revFin s).val - t.val, by omega⟩ *ₖ y t else KField.zero)) := by
          apply finSum_congr; intro s
          rw [← finSum_rev n (fun j =>
            (if h : s.val ≤ j.val then p ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) *ₖ y (revFin j))]
          rw [← finSum_mul_left]
          apply finSum_congr; intro t
          rw [revFin_revFin]
          by_cases hle : s.val ≤ (revFin t).val
          · have hle' : t.val ≤ (revFin s).val := by simp [revFin] at hle ⊢; omega
            simp only [hle, hle', ↓reduceDIte]
            have hidx : (⟨(revFin t).val - s.val, by omega⟩ : Fin n) = ⟨(revFin s).val - t.val, by omega⟩ :=
              Fin.ext (by simp [revFin]; omega)
            rw [hidx, KField.mul_comm (p _) (x s), KField.mul_assoc]
          · have hle' : ¬ (t.val ≤ (revFin s).val) := by simp [revFin] at hle ⊢; omega
            simp [hle, hle', kzero_mul, kmul_zero]

/-- 2. Blockwise polynomial shear on block `b₀`: `(x, y) ↦ (x, y + p(N) x)`. -/
def jAutPolyShear (μ : K) (b₀ : Fin r) (p : Fin (ks b₀) → K) :
    AutPencil (jordanPencil K ks μ) :=
  mkJordanAut μ
    (fun u b s j => if h : b = b₀ then
      if s then u b true j +ₖ polyConv p (fun l => u b false (h ▸ l)) (h ▸ j) else u b false j
      else u b s j)
    (fun u b s j => if h : b = b₀ then
      if s then u b true j -ₖ polyConv p (fun l => u b false (h ▸ l)) (h ▸ j) else u b false j
      else u b s j)
    (fun u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp
        · simp only [↓reduceDIte, ↓reduceIte]; exact kadd_sub_cancel _ _
      · simp [hb])
    (fun u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp
        · simp only [↓reduceDIte, ↓reduceIte]; exact ksub_add_cancel _ _
      · simp [hb])
    (fun u v => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp [jvadd]
        · simp only [↓reduceDIte, ↓reduceIte, jvadd]
          rw [polyConv_add]
          calc (u b true j +ₖ v b true j) +ₖ (polyConv p (u b false) j +ₖ polyConv p (v b false) j)
              = u b true j +ₖ (v b true j +ₖ (polyConv p (u b false) j +ₖ polyConv p (v b false) j)) :=
                KField.add_assoc _ _ _
            _ = u b true j +ₖ (polyConv p (u b false) j +ₖ (v b true j +ₖ polyConv p (v b false) j)) := by
                rw [← KField.add_assoc (v b true j) (polyConv p (u b false) j),
                    KField.add_comm (v b true j) (polyConv p (u b false) j), KField.add_assoc]
            _ = (u b true j +ₖ polyConv p (u b false) j) +ₖ (v b true j +ₖ polyConv p (v b false) j) :=
                (KField.add_assoc _ _ _).symm
      · simp [hb, jvadd])
    (fun c u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp [jvsmul]
        · simp only [↓reduceDIte, ↓reduceIte, jvsmul]
          rw [polyConv_smul, KField.left_distrib]
      · simp [hb, jvsmul])
    (fun u v => by
      unfold jFormA; apply finSum_congr; intro b
      by_cases hb : b = b₀
      · subst hb
        simp only [↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        have hsplit : finSum (ks b) (fun j =>
            (u b false j *ₖ (v b true (revFin j) +ₖ polyConv p (v b false) (revFin j))) -ₖ
            ((u b true (revFin j) +ₖ polyConv p (u b false) (revFin j)) *ₖ v b false j)) =
            finSum (ks b) (fun j => (u b false j *ₖ v b true (revFin j)) -ₖ (u b true (revFin j) *ₖ v b false j)) +ₖ
            finSum (ks b) (fun j => (u b false j *ₖ polyConv p (v b false) (revFin j)) -ₖ
                                    (polyConv p (u b false) (revFin j) *ₖ v b false j)) := by
          rw [← finSum_add]; apply finSum_congr; intro j
          rw [KField.left_distrib, kright_distrib, kneg_add]
          calc (u b false j *ₖ v b true (revFin j) +ₖ u b false j *ₖ polyConv p (v b false) (revFin j)) +ₖ
                (⊝(u b true (revFin j) *ₖ v b false j) +ₖ ⊝(polyConv p (u b false) (revFin j) *ₖ v b false j))
              = u b false j *ₖ v b true (revFin j) +ₖ
                (u b false j *ₖ polyConv p (v b false) (revFin j) +ₖ
                (⊝(u b true (revFin j) *ₖ v b false j) +ₖ ⊝(polyConv p (u b false) (revFin j) *ₖ v b false j))) :=
                KField.add_assoc _ _ _
            _ = u b false j *ₖ v b true (revFin j) +ₖ
                (⊝(u b true (revFin j) *ₖ v b false j) +ₖ
                (u b false j *ₖ polyConv p (v b false) (revFin j) +ₖ
                 ⊝(polyConv p (u b false) (revFin j) *ₖ v b false j))) := by
                rw [← KField.add_assoc (u b false j *ₖ polyConv p (v b false) (revFin j))
                      (⊝(u b true (revFin j) *ₖ v b false j)),
                    KField.add_comm (u b false j *ₖ polyConv p (v b false) (revFin j))
                      (⊝(u b true (revFin j) *ₖ v b false j)), KField.add_assoc]
            _ = ((u b false j *ₖ v b true (revFin j)) -ₖ (u b true (revFin j) *ₖ v b false j)) +ₖ
                ((u b false j *ₖ polyConv p (v b false) (revFin j)) -ₖ
                 (polyConv p (u b false) (revFin j) *ₖ v b false j)) :=
                (KField.add_assoc _ _ _).symm
        rw [hsplit]
        have hcancel : finSum (ks b) (fun j =>
            (u b false j *ₖ polyConv p (v b false) (revFin j)) -ₖ
            (polyConv p (u b false) (revFin j) *ₖ v b false j)) = KField.zero := by
          rw [finSum_sub]
          have heq : finSum (ks b) (fun j => u b false j *ₖ polyConv p (v b false) (revFin j)) =
              finSum (ks b) (fun j => polyConv p (u b false) (revFin j) *ₖ v b false j) := by
            rw [← polyConv_selfAdj p (u b false) (v b false)]
            rw [← finSum_rev (ks b) (fun j => polyConv p (u b false) j *ₖ v b false (revFin j))]
            apply finSum_congr; intro j; rw [revFin_revFin]
          rw [heq, ksub_self]
        rw [hcancel, kadd_zero]
      · simp only [hb, ↓reduceDIte])
    (fun u => by
      funext b s j; unfold jN
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp
        · simp only [↓reduceDIte, ↓reduceIte]
          rw [polyConv_comm_shift]
          by_cases hj : j.val > 0
          · simp [hj]
          · simp [hj, KField.zero_add]
      · simp [hb])

/-- 3. Blockwise polynomial unit scaling on block `b₀`: `(x, y) ↦ (p(N) x, q(N) y)` where `p(N)q(N) = I`. -/
def jAutUnitScale (μ : K) (b₀ : Fin r) (p q : Fin (ks b₀) → K)
    (hpq : ∀ x : Fin (ks b₀) → K, ∀ j, polyConv p (polyConv q x) j = x j)
    (hqp : ∀ x : Fin (ks b₀) → K, ∀ j, polyConv q (polyConv p x) j = x j) :
    AutPencil (jordanPencil K ks μ) :=
  mkJordanAut μ
    (fun u b s j => if h : b = b₀ then
      if s then polyConv q (fun l => u b true (h ▸ l)) (h ▸ j)
      else polyConv p (fun l => u b false (h ▸ l)) (h ▸ j)
      else u b s j)
    (fun u b s j => if h : b = b₀ then
      if s then polyConv p (fun l => u b true (h ▸ l)) (h ▸ j)
      else polyConv q (fun l => u b false (h ▸ l)) (h ▸ j)
      else u b s j)
    (fun u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; exact hqp _ _
        · simp only [↓reduceDIte, ↓reduceIte]; exact hpq _ _
      · simp [hb])
    (fun u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; exact hpq _ _
        · simp only [↓reduceDIte, ↓reduceIte]; exact hqp _ _
      · simp [hb])
    (fun u v => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, jvadd]; exact polyConv_add _ _ _ _
        · simp only [↓reduceDIte, ↓reduceIte, jvadd]; exact polyConv_add _ _ _ _
      · simp [hb, jvadd])
    (fun c u => by
      funext b s j
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, jvsmul]; exact polyConv_smul _ _ _ _
        · simp only [↓reduceDIte, ↓reduceIte, jvsmul]; exact polyConv_smul _ _ _ _
      · simp [hb, jvsmul])
    (fun u v => by
      unfold jFormA; apply finSum_congr; intro b
      by_cases hb : b = b₀
      · subst hb
        simp only [↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        rw [finSum_sub, finSum_sub]
        congr 1
        · rw [polyConv_selfAdj p (u b false) (polyConv q (v b true))]
          apply finSum_congr; intro j; rw [hpq]
        · congr 1
          rw [← finSum_rev (ks b) (fun j => polyConv q (u b true) (revFin j) *ₖ polyConv p (v b false) j)]
          have h1 : finSum (ks b) (fun j =>
              polyConv q (u b true) (revFin (revFin j)) *ₖ polyConv p (v b false) (revFin j)) =
              finSum (ks b) (fun j => u b true j *ₖ polyConv q (polyConv p (v b false)) (revFin j)) := by
            have h2 : finSum (ks b) (fun j =>
                polyConv q (u b true) (revFin (revFin j)) *ₖ polyConv p (v b false) (revFin j)) =
                finSum (ks b) (fun j => polyConv q (u b true) j *ₖ polyConv p (v b false) (revFin j)) := by
              apply finSum_congr; intro j; rw [revFin_revFin]
            rw [h2, polyConv_selfAdj]
          rw [h1]
          rw [← finSum_rev (ks b) (fun j => u b true j *ₖ polyConv q (polyConv p (v b false)) (revFin j))]
          apply finSum_congr; intro j; rw [revFin_revFin, hqp]
      · simp only [hb, ↓reduceDIte])
    (fun u => by
      funext b s j; unfold jN
      by_cases hb : b = b₀
      · subst hb; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; exact polyConv_comm_shift _ _ _
        · simp only [↓reduceDIte, ↓reduceIte]; exact polyConv_comm_shift _ _ _
      · simp [hb])

/-- Helper: adjoint identity for shift between two blocks of sizes `k₁, k₂` with `k₂ ≤ k₁ + d`. -/
theorem finSum_shift_adj (k₁ k₂ d : Nat) (hdom : k₂ ≤ k₁ + d) (c : K)
    (x : Fin k₁ → K) (y : Fin k₂ → K) :
    finSum k₂ (fun j => (if hj : d ≤ j.val then c *ₖ x ⟨j.val - d, by omega⟩ else KField.zero) *ₖ y (revFin j)) =
    finSum k₁ (fun j => x j *ₖ (if hj : k₁ + d - k₂ ≤ (revFin j).val then
      c *ₖ y ⟨(revFin j).val - (k₁ + d - k₂), by simp [revFin]; omega⟩ else KField.zero)) := by
  let d' := k₁ + d - k₂
  have hL : ∀ (n : Nat) (hn : n ≤ k₂),
      finSum n (fun j => (if hj : d ≤ j.val then c *ₖ x ⟨j.val - d, by omega⟩ else KField.zero) *ₖ
        y (revFin ⟨j.val, by omega⟩)) =
      finSum (n - d) (fun s => c *ₖ x ⟨s.val, by omega⟩ *ₖ y ⟨k₂ - 1 - d - s.val, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hzero : ∀ (m : Nat) (hm : m = 0) (f : Fin m → K), finSum m f = KField.zero := by
        intro m hm; subst hm; intro _; rfl
      exact (hzero (0 - d) (by omega) _).symm
    | succ n ih =>
      intro hn
      simp only [finSum, Fin.val_castSucc]
      rw [ih (by omega)]
      by_cases hdn : d ≤ n
      · have hsplit : ∀ (m : Nat) (hm : m = (n - d) + 1) (f : Fin m → K),
            finSum m f = finSum (n - d) (fun s => f ⟨s.val, by omega⟩) +ₖ f ⟨n - d, by omega⟩ := by
          intro m hm; subst hm; intro f; rfl
        rw [hsplit (n + 1 - d) (by omega)]
        congr 1
        simp only [Fin.last, hdn, ↓reduceDIte]
        have hrev : revFin (⟨n, by omega⟩ : Fin k₂) = ⟨k₂ - 1 - d - (n - d), by omega⟩ :=
          Fin.ext (by simp [revFin]; omega)
        rw [hrev]
      · have hzero : ∀ (m : Nat) (hm : m = 0) (f : Fin m → K), finSum m f = KField.zero := by
          intro m hm; subst hm; intro _; rfl
        simp only [Fin.last, hdn, ↓reduceDIte, kzero_mul, kadd_zero]
        rw [hzero (n - d) (by omega), hzero (n + 1 - d) (by omega)]
  have hR : ∀ (n : Nat) (hn : n ≤ k₁),
      finSum n (fun j => x ⟨j.val, by omega⟩ *ₖ
        (if hj : d' ≤ (revFin (⟨j.val, by omega⟩ : Fin k₁)).val then
          c *ₖ y ⟨(revFin (⟨j.val, by omega⟩ : Fin k₁)).val - d', by simp [revFin, d']; omega⟩
        else KField.zero)) =
      finSum (min n (k₂ - d)) (fun s => c *ₖ x ⟨s.val, by omega⟩ *ₖ y ⟨k₂ - 1 - d - s.val, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hzero : ∀ (m : Nat) (hm : m = 0) (f : Fin m → K), finSum m f = KField.zero := by
        intro m hm; subst hm; intro _; rfl
      exact (hzero (min 0 (k₂ - d)) (by omega) _).symm
    | succ n ih =>
      intro hn
      simp only [finSum, Fin.val_castSucc]
      rw [ih (by omega)]
      by_cases hlt : n < k₂ - d
      · have hcond : d' ≤ (revFin (⟨n, by omega⟩ : Fin k₁)).val := by simp [revFin, d']; omega
        have hsplit : ∀ (m1 m2 : Nat) (h1 : m1 = n) (h2 : m2 = n + 1)
            (f1 : Fin m1 → K) (f2 : Fin m2 → K),
            (∀ s : Fin n, f1 ⟨s.val, by omega⟩ = f2 ⟨s.val, by omega⟩) →
            finSum m2 f2 = finSum m1 f1 +ₖ f2 ⟨n, by omega⟩ := by
          intro m1 m2 h1 h2; subst h1; subst h2; intro f1 f2 hfeq
          simp only [finSum]; congr 1; exact (finSum_congr hfeq).symm
        have hsp := hsplit (min n (k₂ - d)) (min (n + 1) (k₂ - d)) (by omega) (by omega)
          (fun s => c *ₖ x ⟨s.val, by omega⟩ *ₖ y ⟨k₂ - 1 - d - s.val, by omega⟩)
          (fun s => c *ₖ x ⟨s.val, by omega⟩ *ₖ y ⟨k₂ - 1 - d - s.val, by omega⟩)
          (fun _ => rfl)
        rw [hsp]
        congr 1
        simp only [Fin.last, hcond, ↓reduceDIte]
        have hy : (⟨(revFin (⟨n, by omega⟩ : Fin k₁)).val - d', by simp [revFin, d']; omega⟩ : Fin k₂) =
            ⟨k₂ - 1 - d - n, by omega⟩ := Fin.ext (by simp [revFin, d']; omega)
        rw [hy, ← KField.mul_assoc, KField.mul_comm (x _) c]
      · have hcond : ¬ (d' ≤ (revFin (⟨n, by omega⟩ : Fin k₁)).val) := by simp [revFin, d']; omega
        simp only [Fin.last, hcond, ↓reduceDIte, kmul_zero, kadd_zero]
        have heq_sum : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → K) (f2 : Fin m2 → K),
            (∀ s : Fin m1, f1 s = f2 ⟨s.val, by omega⟩) → finSum m1 f1 = finSum m2 f2 := by
          intro m1 m2 heq; subst heq; intro f1 f2 hfeq; exact finSum_congr hfeq
        exact heq_sum (min n (k₂ - d)) (min (n + 1) (k₂ - d)) (by omega) _ _ (fun _ => rfl)
  rw [hL k₂ (Nat.le_refl k₂), hR k₁ (Nat.le_refl k₁)]
  have heq_sum : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → K) (f2 : Fin m2 → K),
      (∀ s : Fin m1, f1 s = f2 ⟨s.val, by omega⟩) → finSum m1 f1 = finSum m2 f2 := by
    intro m1 m2 heq; subst heq; intro f1 f2 hfeq; exact finSum_congr hfeq
  exact heq_sum (k₂ - d) (min k₁ (k₂ - d)) (by omega) _ _ (fun _ => rfl)

/-- 4. Elementary block transvection between distinct blocks `b₁ ≠ b₂` with shift `d`
    satisfying `ks b₂ ≤ ks b₁ + d`:
    - on `W` (`false`): adds `c * shift_d(x_{b₁})` to `x_{b₂}`;
    - on `W^*` (`true`): subtracts `c * shift_{k₁ + d - k₂}(y_{b₂})` from `y_{b₁}`. -/
def jAutTransv (μ : K) (b₁ b₂ : Fin r) (hne : b₁ ≠ b₂) (d : Nat)
    (hdom : ks b₂ ≤ ks b₁ + d) (c : K) : AutPencil (jordanPencil K ks μ) :=
  let d' := ks b₁ + d - ks b₂
  mkJordanAut μ
    (fun u b s j =>
      if h2 : b = b₂ then
        if s then u b true j
        else u b false j +ₖ (if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by subst h2; omega⟩ else KField.zero)
      else if h1 : b = b₁ then
        if s then u b true j -ₖ (if hj : d' ≤ j.val then c *ₖ u b₂ true ⟨j.val - d', by subst h1; omega⟩ else KField.zero)
        else u b false j
      else u b s j)
    (fun u b s j =>
      if h2 : b = b₂ then
        if s then u b true j
        else u b false j -ₖ (if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by subst h2; omega⟩ else KField.zero)
      else if h1 : b = b₁ then
        if s then u b true j +ₖ (if hj : d' ≤ j.val then c *ₖ u b₂ true ⟨j.val - d', by subst h1; omega⟩ else KField.zero)
        else u b false j
      else u b s j)
    (fun u => by
      funext b s j
      by_cases h2 : b = b₂
      · subst h2; cases s
        · dsimp only
          by_cases hj : d ≤ j.val
          · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hne, hj, kadd_sub_cancel]
          · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hne, hj, kadd_sub_cancel]
        · simp
      · by_cases h1 : b = b₁
        · subst h1; cases s
          · simp [h2]
          · simp only [h2, ↓reduceDIte, ↓reduceIte, ksub_add_cancel]
        · simp [h2, h1])
    (fun u => by
      funext b s j
      by_cases h2 : b = b₂
      · subst h2; cases s
        · dsimp only
          by_cases hj : d ≤ j.val
          · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hne, hj, ksub_add_cancel]
          · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hne, hj, ksub_add_cancel]
        · simp
      · by_cases h1 : b = b₁
        · subst h1; cases s
          · simp [h2]
          · simp only [h2, ↓reduceDIte, ↓reduceIte, kadd_sub_cancel]
        · simp [h2, h1])
    (fun u v => by
      funext b s j
      by_cases h2 : b = b₂
      · subst h2; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, jvadd]
          by_cases hj : d ≤ j.val
          · simp only [hj, ↓reduceDIte, KField.left_distrib]
            calc (u b false j +ₖ v b false j) +ₖ (c *ₖ u b₁ false ⟨j.val - d, by omega⟩ +ₖ c *ₖ v b₁ false ⟨j.val - d, by omega⟩)
                = u b false j +ₖ (v b false j +ₖ (c *ₖ u b₁ false ⟨j.val - d, by omega⟩ +ₖ c *ₖ v b₁ false ⟨j.val - d, by omega⟩)) :=
                  KField.add_assoc _ _ _
              _ = u b false j +ₖ (c *ₖ u b₁ false ⟨j.val - d, by omega⟩ +ₖ (v b false j +ₖ c *ₖ v b₁ false ⟨j.val - d, by omega⟩)) := by
                  rw [← KField.add_assoc (v b false j) (c *ₖ u b₁ false _),
                      KField.add_comm (v b false j) (c *ₖ u b₁ false _), KField.add_assoc]
              _ = (u b false j +ₖ c *ₖ u b₁ false ⟨j.val - d, by omega⟩) +ₖ (v b false j +ₖ c *ₖ v b₁ false ⟨j.val - d, by omega⟩) :=
                  (KField.add_assoc _ _ _).symm
          · simp [hj, kadd_zero]
        · simp [jvadd]
      · by_cases h1 : b = b₁
        · subst h1; cases s
          · simp [h2, jvadd]
          · simp only [h2, ↓reduceDIte, ↓reduceIte, jvadd]
            by_cases hj : d' ≤ j.val
            · simp only [hj, ↓reduceDIte, KField.left_distrib, kneg_add]
              calc (u b true j +ₖ v b true j) +ₖ (⊝(c *ₖ u b₂ true ⟨j.val - d', by omega⟩) +ₖ ⊝(c *ₖ v b₂ true ⟨j.val - d', by omega⟩))
                  = u b true j +ₖ (v b true j +ₖ (⊝(c *ₖ u b₂ true ⟨j.val - d', by omega⟩) +ₖ ⊝(c *ₖ v b₂ true ⟨j.val - d', by omega⟩))) :=
                    KField.add_assoc _ _ _
                _ = u b true j +ₖ (⊝(c *ₖ u b₂ true ⟨j.val - d', by omega⟩) +ₖ (v b true j +ₖ ⊝(c *ₖ v b₂ true ⟨j.val - d', by omega⟩))) := by
                    rw [← KField.add_assoc (v b true j) (⊝(c *ₖ u b₂ true _)),
                        KField.add_comm (v b true j) (⊝(c *ₖ u b₂ true _)), KField.add_assoc]
                _ = (u b true j -ₖ c *ₖ u b₂ true ⟨j.val - d', by omega⟩) +ₖ (v b true j -ₖ c *ₖ v b₂ true ⟨j.val - d', by omega⟩) :=
                    (KField.add_assoc _ _ _).symm
            · simp [hj, kneg_zero, kadd_zero]
        · simp [h2, h1, jvadd])
    (fun s₀ u => by
      funext b s j
      by_cases h2 : b = b₂
      · subst h2; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, jvsmul]
          by_cases hj : d ≤ j.val
          · simp only [hj, ↓reduceDIte]
            rw [KField.left_distrib, ← KField.mul_assoc, KField.mul_comm c s₀, KField.mul_assoc]
          · simp [hj, kadd_zero]
        · simp [jvsmul]
      · by_cases h1 : b = b₁
        · subst h1; cases s
          · simp [h2, jvsmul]
          · simp only [h2, ↓reduceDIte, ↓reduceIte, jvsmul]
            by_cases hj : d' ≤ j.val
            · simp only [hj, ↓reduceDIte]
              rw [kmul_sub, ← KField.mul_assoc, KField.mul_comm c s₀, KField.mul_assoc]
            · simp [hj, kneg_zero, kadd_zero]
        · simp [h2, h1, jvsmul])
    (fun u v => by
      have hadj := finSum_shift_adj (ks b₁) (ks b₂) d hdom c
      unfold jFormA
      let f_old : Fin r → K := fun b =>
        finSum (ks b) (fun j => (u b false j *ₖ v b true (revFin j)) -ₖ (u b true (revFin j) *ₖ v b false j))
      let diff : K :=
        (finSum (ks b₂) (fun j => (if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ v b₂ true (revFin j))) -ₖ
        (finSum (ks b₂) (fun j => u b₂ true (revFin j) *ₖ (if hj : d ≤ j.val then c *ₖ v b₁ false ⟨j.val - d, by omega⟩ else KField.zero)))
      have hterm : ∀ b : Fin r,
          finSum (ks b) (fun j =>
            ((if h2 : b = b₂ then u b false j +ₖ (if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by subst h2; omega⟩ else KField.zero)
              else if h1 : b = b₁ then u b false j else u b false j) *ₖ
             (if h2 : b = b₂ then v b true (revFin j)
              else if h1 : b = b₁ then v b true (revFin j) -ₖ (if hj : d' ≤ (revFin j).val then c *ₖ v b₂ true ⟨(revFin j).val - d', by subst h1; simp [revFin, d']; omega⟩ else KField.zero)
              else v b true (revFin j))) -ₖ
            ((if h2 : b = b₂ then u b true (revFin j)
              else if h1 : b = b₁ then u b true (revFin j) -ₖ (if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by subst h1; simp [revFin, d']; omega⟩ else KField.zero)
              else u b true (revFin j)) *ₖ
             (if h2 : b = b₂ then v b false j +ₖ (if hj : d ≤ j.val then c *ₖ v b₁ false ⟨j.val - d, by subst h2; omega⟩ else KField.zero)
              else if h1 : b = b₁ then v b false j else v b false j))) =
          f_old b +ₖ (if b = b₂ then diff else if b = b₁ then ⊝diff else KField.zero) := by
        intro b
        by_cases h2 : b = b₂
        · subst h2
          simp only [↓reduceDIte, ↓reduceIte, f_old, diff]
          rw [← finSum_sub, ← finSum_add]
          apply finSum_congr; intro j
          rw [kright_distrib, KField.left_distrib, kneg_add]
          calc (u b false j *ₖ v b true (revFin j) +ₖ
                (if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ v b true (revFin j)) +ₖ
                (⊝(u b true (revFin j) *ₖ v b false j) +ₖ
                 ⊝(u b true (revFin j) *ₖ (if hj : d ≤ j.val then c *ₖ v b₁ false ⟨j.val - d, by omega⟩ else KField.zero)))
              = u b false j *ₖ v b true (revFin j) +ₖ
                ((if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ v b true (revFin j) +ₖ
                (⊝(u b true (revFin j) *ₖ v b false j) +ₖ
                 ⊝(u b true (revFin j) *ₖ (if hj : d ≤ j.val then c *ₖ v b₁ false ⟨j.val - d, by omega⟩ else KField.zero)))) :=
                KField.add_assoc _ _ _
            _ = u b false j *ₖ v b true (revFin j) +ₖ
                (⊝(u b true (revFin j) *ₖ v b false j) +ₖ
                ((if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ v b true (revFin j) +ₖ
                 ⊝(u b true (revFin j) *ₖ (if hj : d ≤ j.val then c *ₖ v b₁ false ⟨j.val - d, by omega⟩ else KField.zero)))) := by
                rw [← KField.add_assoc ((if hj : d ≤ j.val then _ else _) *ₖ _) (⊝(u b true (revFin j) *ₖ v b false j)),
                    KField.add_comm ((if hj : d ≤ j.val then _ else _) *ₖ _) (⊝(u b true (revFin j) *ₖ v b false j)),
                    KField.add_assoc]
            _ = ((u b false j *ₖ v b true (revFin j)) -ₖ (u b true (revFin j) *ₖ v b false j)) +ₖ
                (((if hj : d ≤ j.val then c *ₖ u b₁ false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ v b true (revFin j)) -ₖ
                 (u b true (revFin j) *ₖ (if hj : d ≤ j.val then c *ₖ v b₁ false ⟨j.val - d, by omega⟩ else KField.zero))) :=
                (KField.add_assoc _ _ _).symm
        · by_cases h1 : b = b₁
          · subst h1
            simp only [h2, ↓reduceDIte, ↓reduceIte, f_old, diff]
            have hneg_diff : ⊝(
                (finSum (ks b₂) (fun j => (if hj : d ≤ j.val then c *ₖ u b false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ v b₂ true (revFin j))) -ₖ
                (finSum (ks b₂) (fun j => u b₂ true (revFin j) *ₖ (if hj : d ≤ j.val then c *ₖ v b false ⟨j.val - d, by omega⟩ else KField.zero)))) =
                finSum (ks b) (fun j =>
                  ((if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero) *ₖ v b false j) -ₖ
                  (u b false j *ₖ (if hj : d' ≤ (revFin j).val then c *ₖ v b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero))) := by
              rw [kneg_sub, finSum_sub]
              congr 1
              · have hA1 := hadj (v b false) (u b₂ true)
                have hcomm1 : finSum (ks b₂) (fun j => u b₂ true (revFin j) *ₖ
                    (if hj : d ≤ j.val then c *ₖ v b false ⟨j.val - d, by omega⟩ else KField.zero)) =
                    finSum (ks b₂) (fun j => (if hj : d ≤ j.val then c *ₖ v b false ⟨j.val - d, by omega⟩ else KField.zero) *ₖ
                    u b₂ true (revFin j)) := by apply finSum_congr; intro j; exact KField.mul_comm _ _
                have hcomm2 : finSum (ks b) (fun j =>
                    (if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero) *ₖ v b false j) =
                    finSum (ks b) (fun j => v b false j *ₖ
                    (if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero)) := by
                  apply finSum_congr; intro j; exact KField.mul_comm _ _
                rw [hcomm1, hcomm2, hA1]
              · congr 1; exact hadj (u b false) (v b₂ true)
            rw [hneg_diff, ← finSum_add]
            apply finSum_congr; intro j
            rw [kmul_sub, ksub_mul, kneg_sub]
            calc (u b false j *ₖ v b true (revFin j) -ₖ
                  u b false j *ₖ (if hj : d' ≤ (revFin j).val then c *ₖ v b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero)) +ₖ
                  ((if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero) *ₖ v b false j -ₖ
                   u b true (revFin j) *ₖ v b false j)
                = u b false j *ₖ v b true (revFin j) +ₖ
                  (⊝(u b false j *ₖ (if hj : d' ≤ (revFin j).val then c *ₖ v b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero)) +ₖ
                   ((if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero) *ₖ v b false j -ₖ
                    u b true (revFin j) *ₖ v b false j)) := KField.add_assoc _ _ _
              _ = u b false j *ₖ v b true (revFin j) +ₖ
                  (⊝(u b true (revFin j) *ₖ v b false j) +ₖ
                   ((if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero) *ₖ v b false j -ₖ
                    u b false j *ₖ (if hj : d' ≤ (revFin j).val then c *ₖ v b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero))) := by
                  congr 1
                  rw [KField.add_comm ((if hj : d' ≤ (revFin j).val then _ else _) *ₖ _) (⊝(u b true (revFin j) *ₖ v b false j)),
                      ← KField.add_assoc, KField.add_comm (⊝(u b false j *ₖ _)) (⊝(u b true (revFin j) *ₖ v b false j)),
                      KField.add_assoc, KField.add_comm (⊝(u b false j *ₖ _))]
              _ = (u b false j *ₖ v b true (revFin j) -ₖ u b true (revFin j) *ₖ v b false j) +ₖ
                  ((if hj : d' ≤ (revFin j).val then c *ₖ u b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero) *ₖ v b false j -ₖ
                   u b false j *ₖ (if hj : d' ≤ (revFin j).val then c *ₖ v b₂ true ⟨(revFin j).val - d', by simp [revFin, d']; omega⟩ else KField.zero)) :=
                  (KField.add_assoc _ _ _).symm
          · simp [h2, h1, f_old, kadd_zero]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [finSum_congr hterm, finSum_add]
      have hzero : finSum r (fun b => if b = b₂ then diff else if b = b₁ then ⊝diff else KField.zero) = KField.zero := by
        have hsp : finSum r (fun b => if b = b₂ then diff else if b = b₁ then ⊝diff else KField.zero) =
            finSum r (fun b => (if b = b₂ then diff else KField.zero) +ₖ (if b = b₁ then ⊝diff else KField.zero)) := by
          apply finSum_congr; intro b
          by_cases h2 : b = b₂
          · subst h2; simp [hne.symm, kadd_zero]
          · by_cases h1 : b = b₁
            · subst h1; simp [h2, KField.zero_add]
            · simp [h2, h1, kadd_zero]
        rw [hsp, finSum_add, finSum_single, finSum_single, kadd_right_neg]
      rw [hzero, kadd_zero])
    (fun u => by
      funext b s j; unfold jN
      by_cases h2 : b = b₂
      · subst h2; cases s
        · simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hne.symm]
          by_cases hj : j.val > 0
          · simp only [hj, ↓reduceDIte]
            by_cases hd : d ≤ j.val
            · by_cases hd1 : d ≤ j.val - 1
              · have hpos : j.val - d > 0 := by omega
                simp only [hd, hd1, hpos, ↓reduceDIte]
                have hfin : (⟨j.val - 1 - d, by omega⟩ : Fin (ks b₁)) = ⟨j.val - d - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin]
              · have hpos : ¬ (j.val - d > 0) := by omega
                simp [hd, hd1, hpos, kmul_zero, kadd_zero]
            · have hd1 : ¬ (d ≤ j.val - 1) := by omega
              simp [hd, hd1]
          · have hd : ¬ (d ≤ j.val) ∨ d = 0 := by omega
            cases hd with
            | inl hnd => simp [hj, hnd, kadd_zero]
            | inr hd0 =>
              have hpos : ¬ (j.val - d > 0) := by omega
              simp [hj, hd0, hpos, kmul_zero, kadd_zero]
        · simp
      · by_cases h1 : b = b₁
        · subst h1; cases s
          · simp [h2]
          · simp only [h2, ↓reduceDIte, ↓reduceIte]
            by_cases hj : j.val > 0
            · simp only [hj, ↓reduceDIte]
              by_cases hd : d' ≤ j.val
              · by_cases hd1 : d' ≤ j.val - 1
                · have hpos : j.val - d' > 0 := by omega
                  simp only [hd, hd1, hpos, ↓reduceDIte]
                  have hfin : (⟨j.val - 1 - d', by omega⟩ : Fin (ks b₂)) = ⟨j.val - d' - 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin]
                · have hpos : ¬ (j.val - d' > 0) := by omega
                  simp [hd, hd1, hpos, kmul_zero, kneg_zero, kadd_zero]
              · have hd1 : ¬ (d' ≤ j.val - 1) := by omega
                simp [hd, hd1]
            · have hd : ¬ (d' ≤ j.val) ∨ d' = 0 := by omega
              cases hd with
              | inl hnd => simp [hj, hnd, kneg_zero, kadd_zero]
              | inr hd0 =>
                have hpos : ¬ (j.val - d' > 0) := by omega
                simp [hj, hd0, hpos, kmul_zero, kneg_zero, kadd_zero]
        · simp [h2, h1])

/-- 5. Block swap of two equal-size blocks `b₁, b₂` (`ks b₁ = ks b₂`). -/
def jAutBlockSwap (μ : K) (b₁ b₂ : Fin r) (heq : ks b₁ = ks b₂) :
    AutPencil (jordanPencil K ks μ) :=
  mkJordanAut μ
    (fun u b s j =>
      if h1 : b = b₁ then u b₂ s ⟨j.val, by subst h1; omega⟩
      else if h2 : b = b₂ then u b₁ s ⟨j.val, by subst h2; omega⟩
      else u b s j)
    (fun u b s j =>
      if h1 : b = b₁ then u b₂ s ⟨j.val, by subst h1; omega⟩
      else if h2 : b = b₂ then u b₁ s ⟨j.val, by subst h2; omega⟩
      else u b s j)
    (fun u => by
      funext b s j
      by_cases h1 : b = b₁
      · subst h1
        by_cases h12 : b = b₂
        · subst h12; simp
        · simp [h12, show ¬ (b₂ = b) from fun h => h12 h.symm]
      · by_cases h2 : b = b₂
        · subst h2; simp [h1]
        · simp [h1, h2])
    (fun u => by
      funext b s j
      by_cases h1 : b = b₁
      · subst h1
        by_cases h12 : b = b₂
        · subst h12; simp
        · simp [h12, show ¬ (b₂ = b) from fun h => h12 h.symm]
      · by_cases h2 : b = b₂
        · subst h2; simp [h1]
        · simp [h1, h2])
    (fun u v => by
      funext b s j
      by_cases h1 : b = b₁
      · subst h1; simp [jvadd]
      · by_cases h2 : b = b₂
        · subst h2; simp [h1, jvadd]
        · simp [h1, h2, jvadd])
    (fun c u => by
      funext b s j
      by_cases h1 : b = b₁
      · subst h1; simp [jvsmul]
      · by_cases h2 : b = b₂
        · subst h2; simp [h1, jvsmul]
        · simp [h1, h2, jvsmul])
    (fun u v => by
      unfold jFormA
      by_cases h12 : b₁ = b₂
      · subst h12
        apply finSum_congr; intro b
        by_cases h1 : b = b₁
        · subst h1; simp
        · simp [h1]
      · let f : Fin r → K := fun b =>
          finSum (ks b) (fun j => (u b false j *ₖ v b true (revFin j)) -ₖ (u b true (revFin j) *ₖ v b false j))
        have hswap_sum : finSum r (fun b => if b = b₁ then f b₂ else if b = b₂ then f b₁ else f b) =
            finSum r f := by
          have hdiff : finSum r (fun b => if b = b₁ then f b₂ else if b = b₂ then f b₁ else f b) =
              finSum r (fun b => f b +ₖ ((if b = b₁ then f b₂ -ₖ f b₁ else KField.zero) +ₖ
                                         (if b = b₂ then f b₁ -ₖ f b₂ else KField.zero))) := by
            apply finSum_congr; intro b
            by_cases h1 : b = b₁
            · subst h1; simp only [↓reduceIte, h12, kadd_zero]; rw [KField.add_comm, ksub_add_cancel]
            · by_cases h2 : b = b₂
              · subst h2; simp only [↓reduceIte, h1, KField.zero_add]; rw [KField.add_comm, ksub_add_cancel]
              · simp [h1, h2, kadd_zero]
          rw [hdiff, finSum_add, finSum_add, finSum_single, finSum_single]
          have hc : (f b₂ -ₖ f b₁) +ₖ (f b₁ -ₖ f b₂) = KField.zero := by
            rw [← kneg_sub (f b₂) (f b₁), kadd_right_neg]
          rw [hc, kadd_zero]
        rw [← hswap_sum]
        have hEq2 : ∀ (n1 n2 : Nat) (h : n1 = n2) (a1 b1 c1 d1 : Fin n2 → K),
            finSum n1 (fun j => (a1 ⟨j.val, by omega⟩ *ₖ b1 ⟨(revFin j).val, by omega⟩) -ₖ
                                (c1 ⟨(revFin j).val, by omega⟩ *ₖ d1 ⟨j.val, by omega⟩)) =
            finSum n2 (fun j => (a1 j *ₖ b1 (revFin j)) -ₖ (c1 (revFin j) *ₖ d1 j)) := by
          intro n1 n2 h; subst h; intros; rfl
        apply finSum_congr; intro b
        by_cases h1 : b = b₁
        · subst h1
          simp only [↓reduceDIte, ↓reduceIte, f]
          exact hEq2 (ks b) (ks b₂) heq (u b₂ false) (v b₂ true) (u b₂ true) (v b₂ false)
        · by_cases h2 : b = b₂
          · subst h2
            simp only [h1, ↓reduceDIte, ↓reduceIte, f]
            exact hEq2 (ks b) (ks b₁) heq.symm (u b₁ false) (v b₁ true) (u b₁ true) (v b₁ false)
          · simp [h1, h2, f])
    (fun u => by
      funext b s j; unfold jN
      by_cases h1 : b = b₁
      · subst h1
        by_cases hj : j.val > 0
        · simp [hj]
        · simp [hj]
      · by_cases h2 : b = b₂
        · subst h2
          by_cases hj : j.val > 0
          · simp [h1, hj]
          · simp [h1, hj]
        · simp [h1, h2])

/-! ### Polynomial Convolution Division, Inversion, and Valuation Helpers -/

theorem polyConv_comm {n : Nat} (p q : Fin n → K) (j : Fin n) :
    polyConv p q j = polyConv q p j := by
  unfold polyConv
  -- Reindex s ↦ j - s on {s ≤ j}
  have h1 : ∀ (m : Nat) (hm : m ≤ n),
      finSum m (fun s => if h : s.val ≤ j.val then p ⟨j.val - s.val, by omega⟩ *ₖ q ⟨s.val, by omega⟩ else KField.zero) =
      finSum (min m (j.val + 1)) (fun s => p ⟨j.val - s.val, by omega⟩ *ₖ q ⟨s.val, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hz : ∀ (a : Nat) (ha : a = 0) (f : Fin a → K), finSum a f = KField.zero := by
        intro a ha; subst ha; intro _; rfl
      exact (hz (min 0 (j.val + 1)) (by omega) _).symm
    | succ m ih =>
      intro hm
      simp only [finSum, Fin.val_castSucc]
      rw [ih (by omega)]
      by_cases hle : m ≤ j.val
      · have hsplit : ∀ (m1 m2 : Nat) (h1 : m1 = m) (h2 : m2 = m + 1)
            (f1 : Fin m1 → K) (f2 : Fin m2 → K),
            (∀ s : Fin m, f1 ⟨s.val, by omega⟩ = f2 ⟨s.val, by omega⟩) →
            finSum m2 f2 = finSum m1 f1 +ₖ f2 ⟨m, by omega⟩ := by
          intro m1 m2 h1 h2; subst h1; subst h2; intro f1 f2 hf
          simp only [finSum]; congr 1; exact (finSum_congr hf).symm
        have hsp := hsplit (min m (j.val + 1)) (min (m + 1) (j.val + 1)) (by omega) (by omega)
          (fun s => p ⟨j.val - s.val, by omega⟩ *ₖ q ⟨s.val, by omega⟩)
          (fun s => p ⟨j.val - s.val, by omega⟩ *ₖ q ⟨s.val, by omega⟩)
          (fun _ => rfl)
        rw [hsp]
        simp only [Fin.last, hle, ↓reduceDIte]
      · simp only [Fin.last, hle, ↓reduceDIte, kadd_zero]
        have heq_sum : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → K) (f2 : Fin m2 → K),
            (∀ s : Fin m1, f1 s = f2 ⟨s.val, by omega⟩) → finSum m1 f1 = finSum m2 f2 := by
          intro m1 m2 heq; subst heq; intro f1 f2 hf; exact finSum_congr hf
        exact heq_sum (min m (j.val + 1)) (min (m + 1) (j.val + 1)) (by omega) _ _ (fun _ => rfl)
  have hL := h1 n (Nat.le_refl n)
  have hR : finSum n (fun s => if h : s.val ≤ j.val then q ⟨j.val - s.val, by omega⟩ *ₖ p s else KField.zero) =
      finSum (min n (j.val + 1)) (fun s => q ⟨j.val - s.val, by omega⟩ *ₖ p ⟨s.val, by omega⟩) := by
    have h2 : ∀ (m : Nat) (hm : m ≤ n),
        finSum m (fun s => if h : s.val ≤ j.val then q ⟨j.val - s.val, by omega⟩ *ₖ p ⟨s.val, by omega⟩ else KField.zero) =
        finSum (min m (j.val + 1)) (fun s => q ⟨j.val - s.val, by omega⟩ *ₖ p ⟨s.val, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hz : ∀ (a : Nat) (ha : a = 0) (f : Fin a → K), finSum a f = KField.zero := by
          intro a ha; subst ha; intro _; rfl
        exact (hz (min 0 (j.val + 1)) (by omega) _).symm
      | succ m ih =>
        intro hm
        simp only [finSum, Fin.val_castSucc]
        rw [ih (by omega)]
        by_cases hle : m ≤ j.val
        · have hsplit : ∀ (m1 m2 : Nat) (h1 : m1 = m) (h2 : m2 = m + 1)
              (f1 : Fin m1 → K) (f2 : Fin m2 → K),
              (∀ s : Fin m, f1 ⟨s.val, by omega⟩ = f2 ⟨s.val, by omega⟩) →
              finSum m2 f2 = finSum m1 f1 +ₖ f2 ⟨m, by omega⟩ := by
            intro m1 m2 h1 h2; subst h1; subst h2; intro f1 f2 hf
            simp only [finSum]; congr 1; exact (finSum_congr hf).symm
          have hsp := hsplit (min m (j.val + 1)) (min (m + 1) (j.val + 1)) (by omega) (by omega)
            (fun s => q ⟨j.val - s.val, by omega⟩ *ₖ p ⟨s.val, by omega⟩)
            (fun s => q ⟨j.val - s.val, by omega⟩ *ₖ p ⟨s.val, by omega⟩)
            (fun _ => rfl)
          rw [hsp]
          simp only [Fin.last, hle, ↓reduceDIte]
        · simp only [Fin.last, hle, ↓reduceDIte, kadd_zero]
          have heq_sum : ∀ (m1 m2 : Nat) (heq : m1 = m2) (f1 : Fin m1 → K) (f2 : Fin m2 → K),
              (∀ s : Fin m1, f1 s = f2 ⟨s.val, by omega⟩) → finSum m1 f1 = finSum m2 f2 := by
            intro m1 m2 heq; subst heq; intro f1 f2 hf; exact finSum_congr hf
          exact heq_sum (min m (j.val + 1)) (min (m + 1) (j.val + 1)) (by omega) _ _ (fun _ => rfl)
    exact h2 n (Nat.le_refl n)
  rw [hL, hR]
  have hmin : min n (j.val + 1) = j.val + 1 := by omega
  have hrev_eq : ∀ (M : Nat) (hM : M = j.val + 1)
      (f g : Fin M → K),
      (∀ s : Fin M, f (revFin s) = g s) → finSum M f = finSum M g := by
    intro M _ f g hfg
    rw [← finSum_rev M f]
    exact finSum_congr hfg
  apply hrev_eq (min n (j.val + 1)) hmin
  intro s
  have h1s : (revFin s).val = j.val - s.val := by simp [revFin]; omega
  have h2s : j.val - (revFin s).val = s.val := by omega
  have hf1 : (⟨j.val - (revFin s).val, by omega⟩ : Fin n) = ⟨s.val, by omega⟩ := Fin.ext h2s
  have hf2 : (⟨(revFin s).val, by omega⟩ : Fin n) = ⟨j.val - s.val, by omega⟩ := Fin.ext h1s
  rw [hf1, hf2, KField.mul_comm]

theorem polyConv_assoc {n : Nat} (p q x : Fin n → K) (j : Fin n) :
    polyConv p (polyConv q x) j = polyConv (polyConv p q) x j := by
  unfold polyConv
  calc finSum n (fun s => if h : s.val ≤ j.val then
          p ⟨j.val - s.val, by omega⟩ *ₖ
          finSum n (fun t => if h2 : t.val ≤ s.val then q ⟨s.val - t.val, by omega⟩ *ₖ x t else KField.zero)
        else KField.zero)
      = finSum n (fun s => finSum n (fun t =>
          if h1 : s.val ≤ j.val then
            if h2 : t.val ≤ s.val then p ⟨j.val - s.val, by omega⟩ *ₖ (q ⟨s.val - t.val, by omega⟩ *ₖ x t)
            else KField.zero
          else KField.zero)) := by
          apply finSum_congr; intro s
          by_cases h1 : s.val ≤ j.val
          · simp only [h1, ↓reduceDIte]
            rw [← finSum_mul_left]; apply finSum_congr; intro t
            by_cases h2 : t.val ≤ s.val
            · simp [h2]
            · simp [h2, kmul_zero]
          · simp only [h1, ↓reduceDIte]; symm; exact finSum_zero n
    _ = finSum n (fun t => finSum n (fun s =>
          if h1 : s.val ≤ j.val then
            if h2 : t.val ≤ s.val then p ⟨j.val - s.val, by omega⟩ *ₖ (q ⟨s.val - t.val, by omega⟩ *ₖ x t)
            else KField.zero
          else KField.zero)) := finSum_swap n n _
    _ = finSum n (fun t => if h : t.val ≤ j.val then
          finSum n (fun u => if h2 : u.val ≤ j.val - t.val then
            p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q u else KField.zero) *ₖ x t
        else KField.zero) := by
          apply finSum_congr; intro t
          by_cases ht : t.val ≤ j.val
          · simp only [ht, ↓reduceDIte]
            rw [← finSum_mul_right]
            -- Reindex s ∈ [t, j] to u = s - t ∈ [0, j - t]
            have hshift : ∀ (m : Nat) (hm : m ≤ n),
                finSum m (fun s =>
                  if h1 : s.val ≤ j.val then
                    if h2 : t.val ≤ s.val then
                      p ⟨j.val - s.val, by omega⟩ *ₖ (q ⟨s.val - t.val, by omega⟩ *ₖ x t)
                    else KField.zero
                  else KField.zero) =
                finSum (min (m - t.val) (j.val - t.val + 1)) (fun u =>
                  (p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩) *ₖ x t) := by
              intro m
              induction m with
              | zero =>
                intro _
                have hz : ∀ (a : Nat) (ha : a = 0) (f : Fin a → K), finSum a f = KField.zero := by
                  intro a ha; subst ha; intro _; rfl
                exact (hz _ (by omega) _).symm
              | succ m ih =>
                intro hm
                simp only [finSum, Fin.val_castSucc]
                rw [ih (by omega)]
                by_cases h1 : m ≤ j.val
                · by_cases h2 : t.val ≤ m
                  · have hsplit : ∀ (m1 m2 : Nat) (h1' : m1 = m - t.val) (h2' : m2 = (m - t.val) + 1)
                        (f1 : Fin m1 → K) (f2 : Fin m2 → K),
                        (∀ u : Fin (m - t.val), f1 ⟨u.val, by omega⟩ = f2 ⟨u.val, by omega⟩) →
                        finSum m2 f2 = finSum m1 f1 +ₖ f2 ⟨m - t.val, by omega⟩ := by
                      intro m1 m2 h1' h2'; subst h1'; subst h2'; intro f1 f2 hf
                      simp only [finSum]; congr 1; exact (finSum_congr hf).symm
                    have hsp := hsplit (min (m - t.val) (j.val - t.val + 1))
                      (min (m + 1 - t.val) (j.val - t.val + 1)) (by omega) (by omega)
                      (fun u => (p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩) *ₖ x t)
                      (fun u => (p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩) *ₖ x t)
                      (fun _ => rfl)
                    rw [hsp]; congr 1
                    simp only [Fin.last, h1, h2, ↓reduceDIte]
                    have hp : (⟨j.val - m, by omega⟩ : Fin n) = ⟨j.val - t.val - (m - t.val), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hp, ← KField.mul_assoc]
                  · simp only [Fin.last, h1, h2, ↓reduceDIte, kadd_zero]
                    have heq_s : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
                        (∀ u : Fin a, f1 u = f2 ⟨u.val, by omega⟩) → finSum a f1 = finSum b f2 := by
                      intro a b hab; subst hab; intro f1 f2 hf; exact finSum_congr hf
                    exact heq_s _ _ (by omega) _ _ (fun _ => rfl)
                · simp only [Fin.last, h1, ↓reduceDIte, kadd_zero]
                  have heq_s : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
                      (∀ u : Fin a, f1 u = f2 ⟨u.val, by omega⟩) → finSum a f1 = finSum b f2 := by
                    intro a b hab; subst hab; intro f1 f2 hf; exact finSum_congr hf
                  exact heq_s _ _ (by omega) _ _ (fun _ => rfl)
            have hshift2 : ∀ (m : Nat) (hm : m ≤ n),
                finSum m (fun u =>
                  (if h2 : u.val ≤ j.val - t.val then
                    p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩ else KField.zero) *ₖ x t) =
                finSum (min m (j.val - t.val + 1)) (fun u =>
                  (p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩) *ₖ x t) := by
              intro m
              induction m with
              | zero =>
                intro _
                have hz : ∀ (a : Nat) (ha : a = 0) (f : Fin a → K), finSum a f = KField.zero := by
                  intro a ha; subst ha; intro _; rfl
                exact (hz _ (by omega) _).symm
              | succ m ih =>
                intro hm
                simp only [finSum, Fin.val_castSucc]
                rw [ih (by omega)]
                by_cases h2 : m ≤ j.val - t.val
                · have hsplit : ∀ (m1 m2 : Nat) (h1' : m1 = m) (h2' : m2 = m + 1)
                      (f1 : Fin m1 → K) (f2 : Fin m2 → K),
                      (∀ u : Fin m, f1 ⟨u.val, by omega⟩ = f2 ⟨u.val, by omega⟩) →
                      finSum m2 f2 = finSum m1 f1 +ₖ f2 ⟨m, by omega⟩ := by
                    intro m1 m2 h1' h2'; subst h1'; subst h2'; intro f1 f2 hf
                    simp only [finSum]; congr 1; exact (finSum_congr hf).symm
                  have hsp := hsplit (min m (j.val - t.val + 1)) (min (m + 1) (j.val - t.val + 1))
                    (by omega) (by omega)
                    (fun u => (p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩) *ₖ x t)
                    (fun u => (p ⟨j.val - t.val - u.val, by omega⟩ *ₖ q ⟨u.val, by omega⟩) *ₖ x t)
                    (fun _ => rfl)
                  rw [hsp]; simp only [Fin.last, h2, ↓reduceDIte]
                · simp only [Fin.last, h2, ↓reduceDIte, kzero_mul, kadd_zero]
                  have heq_s : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
                      (∀ u : Fin a, f1 u = f2 ⟨u.val, by omega⟩) → finSum a f1 = finSum b f2 := by
                    intro a b hab; subst hab; intro f1 f2 hf; exact finSum_congr hf
                  exact heq_s _ _ (by omega) _ _ (fun _ => rfl)
            rw [hshift n (Nat.le_refl n), hshift2 n (Nat.le_refl n)]
            have heq_s : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
                (∀ u : Fin a, f1 u = f2 ⟨u.val, by omega⟩) → finSum a f1 = finSum b f2 := by
              intro a b hab; subst hab; intro f1 f2 hf; exact finSum_congr hf
            exact heq_s _ _ (by omega) _ _ (fun _ => rfl)
          · simp only [ht, ↓reduceDIte]
            apply finSum_eq_zero; intro s
            by_cases h1 : s.val ≤ j.val
            · have h2 : ¬ (t.val ≤ s.val) := by omega
              simp [h1, h2]
            · simp [h1]

/-- Triangular division in `K[t]/(t^n)`: given `x, y : Fin n → K` where `x d ≠ 0`,
    `∀ j < d, x j = 0`, and `∀ j < d, y j = 0`, computes `p : Fin n → K` with `polyConv p x = y`! -/
def polyDivAux {n : Nat} (x y : Fin n → K) (d : Fin n) : Nat → K
  | m =>
    if h : m + d.val < n then
      KField.inv (x d) *ₖ
        (y ⟨m + d.val, h⟩ -ₖ finSum m (fun s =>
          have hlt : s.val < m := s.isLt
          polyDivAux x y d s.val *ₖ x ⟨m + d.val - s.val, by omega⟩))
    else KField.zero
termination_by m => m

theorem polyDivAux_eq {n : Nat} (x y : Fin n → K) (d : Fin n)
    (hxd : x d ≠ KField.zero)
    (hx0 : ∀ j : Fin n, j.val < d.val → x j = KField.zero)
    (hy0 : ∀ j : Fin n, j.val < d.val → y j = KField.zero) :
    ∀ j : Fin n, polyConv (fun m => polyDivAux x y d m.val) x j = y j := by
  intro j
  unfold polyConv
  by_cases hj : j.val < d.val
  · rw [hy0 j hj]
    apply finSum_eq_zero; intro s
    by_cases hle : s.val ≤ j.val
    · simp only [hle, ↓reduceDIte]
      rw [hx0 s (by omega), kmul_zero]
    · simp [hle]
  · -- j.val ≥ d.val: let m = j.val - d.val!
    -- Terms with s < d vanish (hx0), terms with s > j vanish, remaining s ∈ [d, j] reindex to t = j - s ∈ [0, m]!
    let m := j.val - d.val
    have hsplit : ∀ (N : Nat) (hN : N ≤ n),
        finSum N (fun s => if h : s.val ≤ j.val then
          polyDivAux x y d (j.val - s.val) *ₖ x ⟨s.val, by omega⟩ else KField.zero) =
        finSum (min (N - d.val) (m + 1)) (fun t =>
          polyDivAux x y d (j.val - (d.val + t.val)) *ₖ x ⟨d.val + t.val, by omega⟩) := by
      intro N
      induction N with
      | zero =>
        intro _
        have hz : ∀ (a : Nat) (ha : a = 0) (f : Fin a → K), finSum a f = KField.zero := by
          intro a ha; subst ha; intro _; rfl
        exact (hz _ (by omega) _).symm
      | succ N ih =>
        intro hN
        simp only [finSum, Fin.val_castSucc]
        rw [ih (by omega)]
        by_cases h1 : N ≤ j.val
        · by_cases h2 : d.val ≤ N
          · have hsp_gen : ∀ (m1 m2 : Nat) (h1' : m1 = N - d.val) (h2' : m2 = (N - d.val) + 1)
                (f1 : Fin m1 → K) (f2 : Fin m2 → K),
                (∀ t : Fin (N - d.val), f1 ⟨t.val, by omega⟩ = f2 ⟨t.val, by omega⟩) →
                finSum m2 f2 = finSum m1 f1 +ₖ f2 ⟨N - d.val, by omega⟩ := by
              intro m1 m2 h1' h2'; subst h1'; subst h2'; intro f1 f2 hf
              simp only [finSum]; congr 1; exact (finSum_congr hf).symm
            have hsp := hsp_gen (min (N - d.val) (m + 1)) (min (N + 1 - d.val) (m + 1))
              (by omega) (by omega)
              (fun t => polyDivAux x y d (j.val - (d.val + t.val)) *ₖ x ⟨d.val + t.val, by omega⟩)
              (fun t => polyDivAux x y d (j.val - (d.val + t.val)) *ₖ x ⟨d.val + t.val, by omega⟩)
              (fun _ => rfl)
            rw [hsp]; congr 1
            simp only [Fin.last, h1, ↓reduceDIte]
            have hdn : d.val + (N - d.val) = N := by omega
            have hfx : (⟨N, by omega⟩ : Fin n) = ⟨d.val + (N - d.val), by omega⟩ := Fin.ext hdn.symm
            have hsub : j.val - (d.val + (N - d.val)) = j.val - N := by omega
            rw [hfx, hsub]
          · simp only [Fin.last, h1, ↓reduceDIte]
            have hNlt : (⟨N, by omega⟩ : Fin n).val < d.val := by dsimp; omega
            rw [hx0 ⟨N, by omega⟩ hNlt, kmul_zero, kadd_zero]
            have heq_s : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
                (∀ t : Fin a, f1 t = f2 ⟨t.val, by omega⟩) → finSum a f1 = finSum b f2 := by
              intro a b hab; subst hab; intro f1 f2 hf; exact finSum_congr hf
            exact heq_s _ _ (by omega) _ _ (fun _ => rfl)
        · simp only [Fin.last, h1, ↓reduceDIte, kadd_zero]
          have heq_s : ∀ (a b : Nat) (hab : a = b) (f1 : Fin a → K) (f2 : Fin b → K),
              (∀ t : Fin a, f1 t = f2 ⟨t.val, by omega⟩) → finSum a f1 = finSum b f2 := by
            intro a b hab; subst hab; intro f1 f2 hf; exact finSum_congr hf
          exact heq_s _ _ (by omega) _ _ (fun _ => rfl)
    rw [hsplit n (Nat.le_refl n)]
    -- Now min (n - d.val) (m + 1) = m + 1; reverse the sum so t = 0 becomes the last term!
    have hmin_eq : min (n - d.val) (m + 1) = m + 1 := by omega
    have hrev : finSum (min (n - d.val) (m + 1)) (fun t =>
          polyDivAux x y d (j.val - (d.val + t.val)) *ₖ x ⟨d.val + t.val, by omega⟩) =
        finSum (m + 1) (fun s =>
          polyDivAux x y d s.val *ₖ x ⟨j.val - s.val, by omega⟩) := by
      have heq_s : ∀ (a : Nat) (ha : a = m + 1) (f : Fin a → K),
          finSum a f = finSum (m + 1) (fun s => f (revFin ⟨s.val, by omega⟩)) := by
        intro a ha; subst ha; intro f; exact (finSum_rev (m + 1) f).symm
      rw [heq_s _ hmin_eq]
      apply finSum_congr; intro s
      have hrv : (revFin (⟨s.val, by omega⟩ : Fin (min (n - d.val) (m + 1)))).val = m - s.val := by
        simp [revFin]; omega
      have h1 : j.val - (d.val + (revFin (⟨s.val, by omega⟩ : Fin (min (n - d.val) (m + 1)))).val) = s.val := by omega
      have h2 : (⟨d.val + (revFin (⟨s.val, by omega⟩ : Fin (min (n - d.val) (m + 1)))).val, by omega⟩ : Fin n) =
          ⟨j.val - s.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2]
    rw [hrev]
    simp only [finSum, Fin.val_castSucc, Fin.val_last]
    have hjm : (⟨j.val - m, by omega⟩ : Fin n) = d := Fin.ext (by dsimp [m]; omega)
    rw [hjm]
    have hunf : polyDivAux x y d m =
        KField.inv (x d) *ₖ
          (y j -ₖ finSum m (fun s => polyDivAux x y d s.val *ₖ x ⟨j.val - s.val, by omega⟩)) := by
      rw [polyDivAux]
      have hm_lt : m + d.val < n := by omega
      simp only [hm_lt, ↓reduceDIte]
      have hjd : (⟨m + d.val, hm_lt⟩ : Fin n) = j := Fin.ext (by dsimp [m]; omega)
      rw [hjd]
      congr 2; congr 1
      apply finSum_congr; intro s
      have hms : (⟨m + d.val - s.val, by omega⟩ : Fin n) = ⟨j.val - s.val, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      rw [hms]
    rw [hunf, KField.mul_assoc, KField.mul_comm (y j -ₖ _) (x d), ← KField.mul_assoc,
        kinv_mul_cancel hxd, KField.one_mul, KField.add_comm, ksub_add_cancel]

/-- Existence of polynomial inverse in `K[t]/(t^n)` for any `p` with `p 0 ≠ 0`. -/
theorem polyConv_unit_inv {n : Nat} (hn : n > 0) (p : Fin n → K)
    (hp0 : p ⟨0, hn⟩ ≠ KField.zero) :
    ∃ q : Fin n → K,
      (∀ x j, polyConv p (polyConv q x) j = x j) ∧
      (∀ x j, polyConv q (polyConv p x) j = x j) := by
  let e0 : Fin n → K := fun j => if j.val = 0 then KField.one else KField.zero
  let q : Fin n → K := fun m => polyDivAux p e0 ⟨0, hn⟩ m.val
  have hqp : ∀ j, polyConv q p j = e0 j :=
    polyDivAux_eq p e0 ⟨0, hn⟩ hp0 (fun j hj => by simp at hj) (fun j hj => by simp at hj)
  have he0_id : ∀ (x : Fin n → K) (j : Fin n), polyConv e0 x j = x j := by
    intro x j
    unfold polyConv
    have h1 : finSum n (fun s => if h : s.val ≤ j.val then e0 ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) =
        finSum n (fun s => if s = j then x j else KField.zero) := by
      apply finSum_congr; intro s
      by_cases hsj : s = j
      · subst hsj; simp [e0, KField.one_mul]
      · by_cases hle : s.val ≤ j.val
        · have hne : j.val - s.val ≠ 0 := by
            have : s.val ≠ j.val := fun h => hsj (Fin.ext h)
            omega
          simp [hle, hsj, e0, hne, kzero_mul]
        · simp [hle, hsj]
    rw [h1, finSum_single]
  refine ⟨q, ?_, ?_⟩
  · intro x j
    rw [polyConv_assoc]
    have hcomm : polyConv p q = e0 := by funext l; rw [polyConv_comm, hqp l]
    rw [hcomm, he0_id]
  · intro x j
    rw [polyConv_assoc]
    have hqpe : polyConv q p = e0 := by funext l; exact hqp l
    rw [hqpe, he0_id]

/-- Existence of minimum nonzero index (valuation / depth) for a nonzero vector `x : Fin n → K`. -/
theorem exists_min_nonzero {n : Nat} (x : Fin n → K) (hx : ∃ j, x j ≠ KField.zero) :
    ∃ d : Fin n, x d ≠ KField.zero ∧ ∀ j : Fin n, j.val < d.val → x j = KField.zero := by
  induction n with
  | zero => rcases hx with ⟨j, _⟩; exact Fin.elim0 j
  | succ n ih =>
    by_cases h0 : x ⟨0, Nat.zero_lt_succ n⟩ ≠ KField.zero
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0, fun j hj => by simp at hj⟩
    · have hx0 : x ⟨0, Nat.zero_lt_succ n⟩ = KField.zero := Classical.byContradiction (fun h => h0 h)
      have hx' : ∃ j : Fin n, x j.succ ≠ KField.zero := by
        rcases hx with ⟨j, hj⟩
        by_cases hpos : j.val > 0
        · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          have heq : (⟨j.val - 1, by omega⟩ : Fin n).succ = j := Fin.ext (by simp [Fin.succ]; omega)
          rw [heq]; exact hj
        · have heq : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hj; exact absurd hx0 hj
      rcases ih (fun j => x j.succ) hx' with ⟨d, hd, hmin⟩
      refine ⟨d.succ, hd, fun j hj => ?_⟩
      by_cases hpos : j.val > 0
      · have heq : (⟨j.val - 1, by omega⟩ : Fin n).succ = j := Fin.ext (by simp [Fin.succ]; omega)
        rw [← heq]; exact hmin ⟨j.val - 1, by omega⟩ (by simp [Fin.succ] at hj ⊢; omega)
      · have heq : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hx0

/-! ### Step 1: Symplectic Elimination to `W` (`side = false`) -/

/-- Eliminate the `W^*`-component (`side = true`) on a single block `b₀` using `jAutSwap` and `jAutPolyShear`. -/
theorem j_elim_block_to_W (μ : K) (b₀ : Fin r) (u : JVec K ks) :
    ∃ φ : AutPencil (jordanPencil K ks μ),
      (∀ j, φ.toFun u b₀ true j = KField.zero) ∧
      (∀ b, b ≠ b₀ → ∀ s j, φ.toFun u b s j = u b s j) := by
  by_cases hy : ∃ j, u b₀ true j ≠ KField.zero
  · rcases exists_min_nonzero (u b₀ true) hy with ⟨dy, hdy, hy_min⟩
    by_cases hx : ∃ j, u b₀ false j ≠ KField.zero
    · rcases exists_min_nonzero (u b₀ false) hx with ⟨dx, hdx, hx_min⟩
      by_cases hle : dx.val ≤ dy.val
      · -- Valuation of x ≤ valuation of y: shear y ↦ y - p(N) x!
        let p : Fin (ks b₀) → K := fun m => ⊝(polyDivAux (u b₀ false) (u b₀ true) dx m.val)
        refine ⟨jAutPolyShear μ b₀ p, ?_, ?_⟩
        · intro j
          dsimp only [jAutPolyShear, mkJordanAut]
          simp only [↓reduceDIte, ↓reduceIte]
          have hneg : polyConv p (u b₀ false) j =
              ⊝(polyConv (fun m => polyDivAux (u b₀ false) (u b₀ true) dx m.val) (u b₀ false) j) := by
            unfold polyConv p
            rw [← finSum_neg]; apply finSum_congr; intro s
            by_cases h : s.val ≤ j.val
            · simp [h, kneg_mul]
            · simp [h, kneg_zero]
          rw [hneg, polyDivAux_eq (u b₀ false) (u b₀ true) dx hdx hx_min (fun l hl => hy_min l (by omega)),
              kadd_right_neg]
        · intro b hne s j; simp [jAutPolyShear, mkJordanAut, hne]
      · -- Valuation of y < valuation of x: first swap (x, y) ↦ (y, -x), then shear!
        let φ1 := jAutSwap (ks := ks) μ b₀
        let u1 := φ1.toFun u
        have hu1_x : ∀ j, u1 b₀ false j = u b₀ true j := fun j => by simp [u1, φ1, jAutSwap, mkJordanAut]
        have hu1_y : ∀ j, u1 b₀ true j = ⊝(u b₀ false j) := fun j => by simp [u1, φ1, jAutSwap, mkJordanAut]
        let p : Fin (ks b₀) → K := fun m => ⊝(polyDivAux (u1 b₀ false) (u1 b₀ true) dy m.val)
        refine ⟨(jAutPolyShear μ b₀ p).comp φ1, ?_, ?_⟩
        · intro j
          dsimp only [AutPencil.comp, jAutPolyShear, mkJordanAut]
          simp only [↓reduceDIte, ↓reduceIte]
          change u1 b₀ true j +ₖ polyConv p (u1 b₀ false) j = KField.zero
          have hneg : polyConv p (u1 b₀ false) j =
              ⊝(polyConv (fun m => polyDivAux (u1 b₀ false) (u1 b₀ true) dy m.val) (u1 b₀ false) j) := by
            unfold polyConv p
            rw [← finSum_neg]; apply finSum_congr; intro s
            by_cases h : s.val ≤ j.val
            · simp [h, kneg_mul]
            · simp [h, kneg_zero]
          rw [hneg, polyDivAux_eq (u1 b₀ false) (u1 b₀ true) dy
                (by rw [hu1_x]; exact hdy)
                (fun l hl => by rw [hu1_x]; exact hy_min l hl)
                (fun l hl => by rw [hu1_y, hx_min l (by omega), kneg_zero]),
              kadd_right_neg]
        · intro b hne s j
          simp [AutPencil.comp, jAutPolyShear, φ1, jAutSwap, mkJordanAut, hne]
    · -- x = 0, y ≠ 0: just swap (0, y) ↦ (y, 0)!
      refine ⟨jAutSwap μ b₀, ?_, ?_⟩
      · intro j
        have hx0 : u b₀ false j = KField.zero := Classical.byContradiction (fun h => hx ⟨j, h⟩)
        simp [jAutSwap, mkJordanAut, hx0, kneg_zero]
      · intro b hne s j; simp [jAutSwap, mkJordanAut, hne]
  · -- y = 0 already!
    refine ⟨AutPencil.id _, ?_, fun _ _ _ _ => rfl⟩
    intro j; exact Classical.byContradiction (fun h => hy ⟨j, h⟩)

/-- Step 1 (Full Symplectic Elimination to `W`):
    Every vector `u ∈ V_J(μ)` is `Aut(V_J(μ), J)`-equivalent to a vector in `W ⊕ {0}`! -/
theorem j_elim_to_W (μ : K) (u : JVec K ks) :
    ∃ φ : AutPencil (jordanPencil K ks μ), ∀ b j, φ.toFun u b true j = KField.zero := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ r),
      ∃ φ : AutPencil (jordanPencil K ks μ),
        ∀ (b : Fin r), b.val < m → ∀ j, φ.toFun u b true j = KField.zero := by
    intro m
    induction m with
    | zero => intro _; exact ⟨AutPencil.id _, fun _ hb => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨φ1, h1⟩
      let b₀ : Fin r := ⟨m, hm⟩
      rcases j_elim_block_to_W μ b₀ (φ1.toFun u) with ⟨φ2, h2_b0, h2_other⟩
      refine ⟨φ2.comp φ1, fun b hb j => ?_⟩
      by_cases heq : b = b₀
      · subst heq; exact h2_b0 j
      · have hlt : b.val < m := by
          have : b.val ≠ m := fun h => heq (Fin.ext h)
          omega
        change φ2.toFun (φ1.toFun u) b true j = KField.zero
        rw [h2_other b heq true j, h1 b hlt j]
  rcases hprefix r (Nat.le_refl r) with ⟨φ, hφ⟩
  exact ⟨φ, fun b => hφ b b.isLt⟩

/-! ### Step 2: Unit Normalization to Pure Monomials on `W` -/

def isMonomialOnBlock {n : Nat} (x : Fin n → K) : Prop :=
  (∀ j, x j = KField.zero) ∨
  (∃ d : Fin n, ∀ j : Fin n, x j = if j = d then KField.one else KField.zero)

theorem j_unit_normalize_block (μ : K) (b₀ : Fin r) (u : JVec K ks)
    (hW : ∀ b j, u b true j = KField.zero) :
    ∃ φ : AutPencil (jordanPencil K ks μ),
      (∀ b j, φ.toFun u b true j = KField.zero) ∧
      isMonomialOnBlock (φ.toFun u b₀ false) ∧
      (∀ b, b ≠ b₀ → ∀ s j, φ.toFun u b s j = u b s j) := by
  by_cases hx : ∃ j, u b₀ false j ≠ KField.zero
  · rcases exists_min_nonzero (u b₀ false) hx with ⟨d, hd, hmin⟩
    have hkpos : ks b₀ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) d.isLt
    -- Write u b₀ false = polyConv p e_d where p(m) = u b₀ false (d + m)!
    let p : Fin (ks b₀) → K := fun m =>
      if h : m.val + d.val < ks b₀ then u b₀ false ⟨m.val + d.val, h⟩ else KField.zero
    have hp0 : p ⟨0, hkpos⟩ ≠ KField.zero := by
      dsimp [p]
      have h0 : 0 + d.val < ks b₀ := by omega
      simp only [h0, ↓reduceDIte]
      have hd' : (⟨0 + d.val, h0⟩ : Fin (ks b₀)) = d := Fin.ext (by simp)
      rw [hd']; exact hd
    rcases polyConv_unit_inv hkpos p hp0 with ⟨q, hpq, hqp⟩
    let φ := jAutUnitScale (ks := ks) μ b₀ q p hqp hpq
    refine ⟨φ, ?_, ?_, ?_⟩
    · intro b j
      by_cases hb : b = b₀
      · subst hb
        dsimp only [φ, jAutUnitScale, mkJordanAut]
        simp only [↓reduceDIte, ↓reduceIte]
        unfold polyConv
        apply finSum_eq_zero; intro s
        by_cases hle : s.val ≤ j.val
        · simp [hle, hW b s, kmul_zero]
        · simp [hle]
      · simp [φ, jAutUnitScale, mkJordanAut, hb, hW b j]
    · right; refine ⟨d, fun j => ?_⟩
      dsimp only [φ, jAutUnitScale, mkJordanAut]
      simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      let ed : Fin (ks b₀) → K := fun l => if l = d then KField.one else KField.zero
      have hped : u b₀ false = polyConv p ed := by
        funext l
        unfold polyConv
        have h1 : finSum (ks b₀) (fun s => if h : s.val ≤ l.val then p ⟨l.val - s.val, by omega⟩ *ₖ ed s else KField.zero) =
            finSum (ks b₀) (fun s => if s = d then u b₀ false l else KField.zero) := by
          apply finSum_congr; intro s
          by_cases hsd : s = d
          · subst hsd
            simp only [↓reduceIte, ed]
            by_cases hdl : s.val ≤ l.val
            · simp only [hdl, ↓reduceDIte, kmul_one, p]
              have hlt : l.val - s.val + s.val < ks b₀ := by omega
              simp only [hlt, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp; omega
            · simp only [hdl, ↓reduceDIte]
              exact (hmin l (by omega)).symm
          · by_cases hsl : s.val ≤ l.val
            · simp [hsl, hsd, ed, kmul_zero]
            · simp [hsl, hsd]
        rw [h1, finSum_single]
      rw [hped, hqp ed j]
    · intro b hne s j; simp [φ, jAutUnitScale, mkJordanAut, hne]
  · refine ⟨AutPencil.id _, hW, Or.inl (fun j => Classical.byContradiction (fun h => hx ⟨j, h⟩)),
            fun _ _ _ _ => rfl⟩

/-- Step 2 (Full Unit Normalization): every `u ∈ W ⊕ {0}` is `Aut`-equivalent to a vector in `W ⊕ {0}`
    that is either `0` or a pure monomial `e_{b, d_b}` on each block `b`. -/
theorem j_unit_normalize (μ : K) (u : JVec K ks) (hW : ∀ b j, u b true j = KField.zero) :
    ∃ φ : AutPencil (jordanPencil K ks μ),
      (∀ b j, φ.toFun u b true j = KField.zero) ∧
      (∀ b, isMonomialOnBlock (φ.toFun u b false)) := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ r),
      ∃ φ : AutPencil (jordanPencil K ks μ),
        (∀ b j, φ.toFun u b true j = KField.zero) ∧
        (∀ (b : Fin r), b.val < m → isMonomialOnBlock (φ.toFun u b false)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨AutPencil.id _, hW, fun _ hb => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨φ1, hW1, hM1⟩
      let b₀ : Fin r := ⟨m, hm⟩
      rcases j_unit_normalize_block μ b₀ (φ1.toFun u) hW1 with ⟨φ2, hW2, hM2, hother⟩
      refine ⟨φ2.comp φ1, hW2, fun b hb => ?_⟩
      by_cases heq : b = b₀
      · subst heq; exact hM2
      · have hlt : b.val < m := by
          have : b.val ≠ m := fun h => heq (Fin.ext h)
          omega
        have hEq : (φ2.comp φ1).toFun u b false = φ1.toFun u b false := by
          funext j; exact hother b heq false j
        rw [hEq]; exact hM1 b hlt
  rcases hprefix r (Nat.le_refl r) with ⟨φ, hW', hM'⟩
  exact ⟨φ, hW', fun b => hM' b b.isLt⟩

/-! ### Step 3: Strict Staircase Canonical Form & Height-Depth Completeness -/

/-- A vector `u` is in **strict staircase** canonical form if:
    1. `u` lies in `W ⊕ {0}`;
    2. every block `b` is either `0` or a pure monomial `e_{b, d_b}`;
    3. no two distinct nonzero blocks `b₁ ≠ b₂` satisfy `d₁ ≤ d₂ ∧ ks b₂ - d₂ ≤ ks b₁ - d₁`. -/
structure IsStrictStaircase (u : JVec K ks) : Prop where
  in_W : ∀ b j, u b true j = KField.zero
  monomial : ∀ b, isMonomialOnBlock (u b false)
  strict : ∀ (b₁ b₂ : Fin r) (d₁ : Fin (ks b₁)) (d₂ : Fin (ks b₂)),
    b₁ ≠ b₂ → u b₁ false d₁ ≠ KField.zero → u b₂ false d₂ ≠ KField.zero →
    ¬ (d₁.val ≤ d₂.val ∧ ks b₂ - d₂.val ≤ ks b₁ - d₁.val)

/-- Count of nonzero blocks of `u` on `W`. -/
noncomputable def countNonzeroBlocks (u : JVec K ks) : Nat :=
  let rec go : (m : Nat) → m ≤ r → Nat
    | 0, _ => 0
    | m + 1, hm =>
      go m (by omega) + (if Classical.propDecidable (∃ j, u ⟨m, hm⟩ false j ≠ KField.zero) |>.decide then 1 else 0)
  go r (Nat.le_refl r)

theorem countNonzeroBlocks_lt_of_kill (u v : JVec K ks) (b₀ : Fin r)
    (hu : ∃ j, u b₀ false j ≠ KField.zero)
    (hv : ∀ j, v b₀ false j = KField.zero)
    (hother : ∀ b, b ≠ b₀ → ∀ j, v b false j = u b false j) :
    countNonzeroBlocks v < countNonzeroBlocks u := by
  unfold countNonzeroBlocks
  have hle_lt : ∀ (m : Nat) (hm : m ≤ r),
      (countNonzeroBlocks.go v m hm ≤ countNonzeroBlocks.go u m hm) ∧
      (b₀.val < m → countNonzeroBlocks.go v m hm < countNonzeroBlocks.go u m hm) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Nat.le_refl 0, fun h => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨hle, hlt⟩
      simp only [countNonzeroBlocks.go]
      let bm : Fin r := ⟨m, hm⟩
      by_cases hbm : bm = b₀
      · subst hbm
        have h1 : (Classical.propDecidable (∃ j, v bm false j ≠ KField.zero)).decide = false := by
          simp only [decide_eq_false_iff_not]; rintro ⟨j, hj⟩; exact hj (hv j)
        have h2 : (Classical.propDecidable (∃ j, u bm false j ≠ KField.zero)).decide = true := by
          simp only [decide_eq_true_iff]; exact hu
        rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, fun _ => by omega⟩
      · have hiff : (∃ j, v bm false j ≠ KField.zero) ↔ (∃ j, u bm false j ≠ KField.zero) := by
          constructor <;> (rintro ⟨j, hj⟩; refine ⟨j, ?_⟩; first | rw [← hother bm hbm j]; exact hj | rw [hother bm hbm j]; exact hj)
        have hdec : (Classical.propDecidable (∃ j, v bm false j ≠ KField.zero)).decide =
                    (Classical.propDecidable (∃ j, u bm false j ≠ KField.zero)).decide := by
          by_cases h : ∃ j, u bm false j ≠ KField.zero
          · simp [h, hiff.mpr h]
          · simp [h, show ¬ (∃ j, v bm false j ≠ KField.zero) from fun hv' => h (hiff.mp hv')]
        dsimp only [bm] at hdec
        rw [hdec]
        refine ⟨by omega, fun hbm_lt => ?_⟩
        have hlt_m : b₀.val < m := by
          have : b₀.val ≠ m := fun h => hbm (Fin.ext h.symm)
          omega
        have := hlt hlt_m
        omega
  exact (hle_lt r (Nat.le_refl r)).2 b₀.isLt

/-- Step 3 (Strict Staircase Reduction):
    Every vector `u ∈ V_J(μ)` is `Aut(V_J(μ), J)`-equivalent to a strict staircase vector! -/
theorem j_staircase_reduce (μ : K) (u : JVec K ks) :
    ∃ φ : AutPencil (jordanPencil K ks μ), IsStrictStaircase (φ.toFun u) := by
  rcases j_elim_to_W μ u with ⟨φ0, hW0⟩
  rcases j_unit_normalize μ (φ0.toFun u) hW0 with ⟨φ1, hW1, hM1⟩
  -- Strong induction on countNonzeroBlocks
  suffices hred : ∀ (n : Nat) (v : JVec K ks),
      countNonzeroBlocks v ≤ n →
      (∀ b j, v b true j = KField.zero) →
      (∀ b, isMonomialOnBlock (v b false)) →
      ∃ ψ : AutPencil (jordanPencil K ks μ), IsStrictStaircase (ψ.toFun v) by
    rcases hred (countNonzeroBlocks ((φ1.comp φ0).toFun u)) ((φ1.comp φ0).toFun u)
      (Nat.le_refl _) hW1 hM1 with ⟨ψ, hS⟩
    exact ⟨ψ.comp (φ1.comp φ0), hS⟩
  intro n
  induction n with
  | zero =>
    intro v hcnt hW hM
    refine ⟨AutPencil.id _, ⟨hW, hM, fun b₁ b₂ d₁ d₂ hne hd1 hd2 hdom => ?_⟩⟩
    let v' : JVec K ks := fun b s j => if b = b₁ then KField.zero else v b s j
    have hlt := countNonzeroBlocks_lt_of_kill v v' b₁ ⟨d₁, hd1⟩ (fun j => by simp [v'])
      (fun b hb j => by simp [v', hb])
    omega
  | succ n ih =>
    intro v hcnt hW hM
    by_cases hstrict : ∀ (b₁ b₂ : Fin r) (d₁ : Fin (ks b₁)) (d₂ : Fin (ks b₂)),
        b₁ ≠ b₂ → v b₁ false d₁ ≠ KField.zero → v b₂ false d₂ ≠ KField.zero →
        ¬ (d₁.val ≤ d₂.val ∧ ks b₂ - d₂.val ≤ ks b₁ - d₁.val)
    · exact ⟨AutPencil.id _, ⟨hW, hM, hstrict⟩⟩
    · -- There exist b₁ ≠ b₂ with d₁ ≤ d₂ and ks b₂ - d₂ ≤ ks b₁ - d₁!
      have hex : ∃ (b₁ b₂ : Fin r) (d₁ : Fin (ks b₁)) (d₂ : Fin (ks b₂)),
          b₁ ≠ b₂ ∧ v b₁ false d₁ ≠ KField.zero ∧ v b₂ false d₂ ≠ KField.zero ∧
          d₁.val ≤ d₂.val ∧ ks b₂ - d₂.val ≤ ks b₁ - d₁.val := by
        apply Classical.byContradiction; intro h
        apply hstrict; intro b₁ b₂ d₁ d₂ hne hd1 hd2 hdom
        exact h ⟨b₁, b₂, d₁, d₂, hne, hd1, hd2, hdom.1, hdom.2⟩
      rcases hex with ⟨b₁, b₂, d₁, d₂, hne, hd1, hd2, hle, hht⟩
      have hdom : ks b₂ ≤ ks b₁ + (d₂.val - d₁.val) := by omega
      -- Since v is monomial on b₁ and b₂, v b₁ false = e_{d₁} and v b₂ false = e_{d₂}!
      have hv1 : ∀ j, v b₁ false j = if j = d₁ then KField.one else KField.zero := by
        cases hM b₁ with
        | inl h0 => exact absurd (h0 d₁) hd1
        | inr h =>
          rcases h with ⟨d₁', hd1'⟩
          have heq : d₁ = d₁' := by
            apply Classical.byContradiction; intro hneq
            have := hd1' d₁; simp [hneq] at this; exact hd1 this
          subst heq; exact hd1'
      have hv2 : ∀ j, v b₂ false j = if j = d₂ then KField.one else KField.zero := by
        cases hM b₂ with
        | inl h0 => exact absurd (h0 d₂) hd2
        | inr h =>
          rcases h with ⟨d₂', hd2'⟩
          have heq : d₂ = d₂' := by
            apply Classical.byContradiction; intro hneq
            have := hd2' d₂; simp [hneq] at this; exact hd2 this
          subst heq; exact hd2'
      -- Apply jAutTransv b₁ b₂ (d₂ - d₁) (-1) to kill block b₂!
      let ψ1 := jAutTransv (ks := ks) μ b₁ b₂ hne (d₂.val - d₁.val) hdom (⊝(KField.one : K))
      let v1 := ψ1.toFun v
      have hv1_W : ∀ b j, v1 b true j = KField.zero := by
        intro b j
        dsimp only [v1, ψ1, jAutTransv, mkJordanAut]
        by_cases h2 : b = b₂
        · subst h2; simp [hW b j]
        · by_cases h1 : b = b₁
          · subst h1
            by_cases hj : ks b + (d₂.val - d₁.val) - ks b₂ ≤ j.val
            · simp [h2, hj, hW b j, hW b₂, kmul_zero, kneg_zero, kadd_zero]
            · simp [h2, hj, hW b j, kneg_zero, kadd_zero]
          · simp [h2, h1, hW b j]
      have hv1_b2 : ∀ j, v1 b₂ false j = KField.zero := by
        intro j
        dsimp only [v1, ψ1, jAutTransv, mkJordanAut]
        simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        rw [hv2 j]
        by_cases hj : d₂.val - d₁.val ≤ j.val
        · simp only [hj, ↓reduceDIte]
          rw [hv1 ⟨j.val - (d₂.val - d₁.val), by omega⟩]
          by_cases hjd : j = d₂
          · subst hjd
            have heq : (⟨j.val - (j.val - d₁.val), by omega⟩ : Fin (ks b₁)) = d₁ := Fin.ext (by dsimp; omega)
            simp [heq, kneg_mul, KField.one_mul, kadd_right_neg]
          · have hneq : (⟨j.val - (d₂.val - d₁.val), by omega⟩ : Fin (ks b₁)) ≠ d₁ := by
              intro h; apply hjd; apply Fin.ext
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hjd, hneq, kmul_zero, kadd_zero]
        · simp only [hj, ↓reduceDIte, kadd_zero]
          have hneq : j ≠ d₂ := by intro h; subst h; omega
          simp [hneq]
      have hv1_other : ∀ b, b ≠ b₂ → ∀ j, v1 b false j = v b false j := by
        intro b hb j
        dsimp only [v1, ψ1, jAutTransv, mkJordanAut]
        by_cases h1 : b = b₁
        · subst h1; simp [hb]
        · simp [hb, h1]
      have hv1_M : ∀ b, isMonomialOnBlock (v1 b false) := by
        intro b
        by_cases hb : b = b₂
        · subst hb; exact Or.inl hv1_b2
        · have heq : v1 b false = v b false := by funext j; exact hv1_other b hb j
          rw [heq]; exact hM b
      have hlt_cnt : countNonzeroBlocks v1 < countNonzeroBlocks v :=
        countNonzeroBlocks_lt_of_kill v v1 b₂ ⟨d₂, hd2⟩ hv1_b2 hv1_other
      rcases ih v1 (by omega) hv1_W hv1_M with ⟨ψ2, hS⟩
      exact ⟨ψ2.comp ψ1, hS⟩

/-! ### Intrinsic Height-Depth Invariant & Complete Orbit Theorem for Single-Eigenvalue Jordan Pencils -/

/-- `InImJ d u` means `u ∈ im(N^d)`. -/
def InImJ (d : Nat) (u : JVec K ks) : Prop :=
  ∃ w : JVec K ks, jNIter d w = u

theorem inImJ_iff (d : Nat) (u : JVec K ks) :
    InImJ d u ↔ ∀ b s (j : Fin (ks b)), j.val < d → u b s j = KField.zero := by
  constructor
  · rintro ⟨w, rfl⟩ b s j hj
    rw [jNIter_eq]
    have hnot : ¬ (d ≤ j.val) := by omega
    simp [hnot]
  · intro h
    refine ⟨fun b s j => if hj : j.val + d < ks b then u b s ⟨j.val + d, hj⟩ else KField.zero, ?_⟩
    funext b s j
    rw [jNIter_eq]
    by_cases hd : d ≤ j.val
    · simp only [hd, ↓reduceDIte]
      have hlt : j.val - d + d < ks b := by omega
      simp only [hlt, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [hd, ↓reduceDIte]
      exact (h b s j (by omega)).symm

/-- `u ∈ im(N^j)` after applying `N^i`, equivalently: every coordinate `(b, s, l)` with `l < j - i`
    or `l + i < ks b` vanishes appropriately. -/
theorem inImJ_jNIter_iff (i j : Nat) (u : JVec K ks) :
    InImJ j (jNIter i u) ↔
    ∀ b s (l : Fin (ks b)), l.val + i < j → l.val + i < ks b → u b s l = KField.zero := by
  rw [inImJ_iff]
  constructor
  · intro h b s l hlt1 hlt2
    have h1 := h b s ⟨l.val + i, hlt2⟩ hlt1
    rw [jNIter_eq] at h1
    have hi : i ≤ l.val + i := by omega
    simp only [hi, ↓reduceDIte] at h1
    have hl : (⟨l.val + i - i, by omega⟩ : Fin (ks b)) = l := Fin.ext (by dsimp; omega)
    rw [hl] at h1; exact h1
  · intro h b s l hlj
    rw [jNIter_eq]
    by_cases hi : i ≤ l.val
    · simp only [hi, ↓reduceDIte]
      exact h b s ⟨l.val - i, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · simp [hi]

/-- The complete height-depth (Ulm / staircase) invariant of a vector in `V_J(μ)`:
    `∀ i j, N^i u ∈ im(N^j) ↔ N^i v ∈ im(N^j)`. -/
def SameHeightDepth (u v : JVec K ks) : Prop :=
  ∀ i j : Nat, InImJ j (jNIter i u) ↔ InImJ j (jNIter i v)

theorem sameHeightDepth_of_aut {μ : K} (φ : AutPencil (jordanPencil K ks μ)) (u : JVec K ks) :
    SameHeightDepth u (φ.toFun u) := by
  intro i j
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨φ.toFun w, ?_⟩
    rw [← jordan_aut_comm_NIter φ j w, hw, jordan_aut_comm_NIter φ i u]
  · rintro ⟨w, hw⟩
    refine ⟨φ.invFun w, ?_⟩
    have h1 : φ.symm.toFun (jNIter j w) = φ.symm.toFun (jNIter i (φ.toFun u)) := congrArg φ.symm.toFun hw
    rw [jordan_aut_comm_NIter φ.symm j w, jordan_aut_comm_NIter φ.symm i (φ.toFun u)] at h1
    change jNIter j (φ.invFun w) = jNIter i (φ.invFun (φ.toFun u)) at h1
    rw [φ.left_inv] at h1
    exact h1

/-- Key staircase lemma: a strict staircase `u` has a nonzero block with `(depth = d, height = h)`
    IFF `N^{h-1} u ∈ im(N^{d + h - 1})` fails? More precisely:
    `u` has a nonzero block at `(d, h)` (`h ≥ 1`) IFF:
    - `¬ InImJ (d + h) (jNIter (h - 1) u)` is FALSE? Wait: check the exact indicator!
    For a block `(d', h')` (size `k' = d' + h'`):
    `InImJ j (jNIter i u)` holds for block `(d', h')` iff `¬ (d' + i < j ∧ d' + i < d' + h')`,
    i.e., iff `h' ≤ i ∨ j ≤ d' + i`!
    So `¬ InImJ j (jNIter i u)` iff `∃ block (d', h')` of `u` with `i < h' ∧ d' + i < j`!
    Therefore, a pair `(d, h)` (`h ≥ 1`) is a block of the strict staircase `u` IFF:
    1. `∃ (d', h')` with `h - 1 < h' ∧ d' + (h - 1) < d + h` (i.e. `h ≤ h' ∧ d' ≤ d`), AND
    2. `¬ ∃ (d', h')` with `h < h' ∧ d' ≤ d`, AND
    3. `¬ ∃ (d', h')` with `h ≤ h' ∧ d' < d`!
    CHECK THAT!!
    Because in a strict staircase, there are NO TWO DISTINCT blocks with `(d' ≤ d ∧ h' ≥ h)`!
    So `(d, h)` is a block of `u` IFF:
    - `¬ InImJ (d + h) (jNIter (h - 1) u)` (exists block with `h' ≥ h ∧ d' ≤ d`),
    - `InImJ (d + h + 1) (jNIter h u)` (no block with `h' > h ∧ d' ≤ d`), AND
    - `InImJ (d + h - 1) (jNIter (h - 1) u)` (no block with `h' ≥ h ∧ d' < d`, when `d ≥ 1`)! -/
theorem staircase_has_block_iff (u : JVec K ks) (hS : IsStrictStaircase u) (d h : Nat) (hh : h ≥ 1) :
    (∃ (b : Fin r) (db : Fin (ks b)), db.val = d ∧ ks b - d = h ∧ u b false db ≠ KField.zero) ↔
    (¬ InImJ (d + h) (jNIter (h - 1) u) ∧
     InImJ (d + h + 1) (jNIter h u) ∧
     (d = 0 ∨ InImJ (d + h - 1) (jNIter (h - 1) u))) := by
  have hneg_im : ∀ i j, (¬ InImJ j (jNIter i u)) ↔
      ∃ (b : Fin r) (db : Fin (ks b)), db.val + i < j ∧ db.val + i < ks b ∧ u b false db ≠ KField.zero := by
    intro i j
    rw [inImJ_jNIter_iff]
    constructor
    · intro hnot
      apply Classical.byContradiction; intro h
      apply hnot; intro b s l h1 h2
      cases s with
      | true => exact hS.in_W b l
      | false =>
        apply Classical.byContradiction; intro hne
        exact h ⟨b, l, h1, h2, hne⟩
    · rintro ⟨b, db, h1, h2, hne⟩ hall
      exact hne (hall b false db h1 h2)
  constructor
  · rintro ⟨b, db, hdb, hht, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hneg_im]; exact ⟨b, db, by omega, by omega, hne⟩
    · apply Classical.byContradiction; intro hnot
      rw [hneg_im] at hnot
      rcases hnot with ⟨b', db', h1, h2, hne'⟩
      by_cases heq : b' = b
      · subst heq
        cases hS.monomial b' with
        | inl h0 => exact hne (h0 db)
        | inr hm =>
          rcases hm with ⟨dm, hdm⟩
          have hd1 : db = dm := Classical.byContradiction (fun hneq => hne (by rw [hdm]; simp [hneq]))
          have hd2 : db' = dm := Classical.byContradiction (fun hneq => hne' (by rw [hdm]; simp [hneq]))
          rw [hd1, ← hd2] at hdb; omega
      · exact hS.strict b' b db' db heq hne' hne ⟨by omega, by omega⟩
    · by_cases hd0 : d = 0
      · exact Or.inl hd0
      · right
        apply Classical.byContradiction; intro hnot
        rw [hneg_im] at hnot
        rcases hnot with ⟨b', db', h1, h2, hne'⟩
        by_cases heq : b' = b
        · subst heq
          cases hS.monomial b' with
          | inl h0 => exact hne (h0 db)
          | inr hm =>
            rcases hm with ⟨dm, hdm⟩
            have hd1 : db = dm := Classical.byContradiction (fun hneq => hne (by rw [hdm]; simp [hneq]))
            have hd2 : db' = dm := Classical.byContradiction (fun hneq => hne' (by rw [hdm]; simp [hneq]))
            rw [hd1, ← hd2] at hdb; omega
        · exact hS.strict b' b db' db heq hne' hne ⟨by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    rw [hneg_im] at h1
    rcases h1 with ⟨b, db, hlt1, hlt2, hne⟩
    refine ⟨b, db, ?_, ?_, hne⟩
    · by_cases hd0 : d = 0
      · omega
      · have h3' : InImJ (d + h - 1) (jNIter (h - 1) u) := h3.resolve_left hd0
        rw [inImJ_jNIter_iff] at h3'
        by_cases hlt : db.val < d
        · exact absurd (h3' b false db (by omega) (by omega)) hne
        · omega
    · rw [inImJ_jNIter_iff] at h2
      by_cases hgt : ks b - db.val > h
      · exact absurd (h2 b false db (by omega) (by omega)) hne
      · have hdb_eq : db.val = d := by
          by_cases hd0 : d = 0
          · omega
          · have h3' : InImJ (d + h - 1) (jNIter (h - 1) u) := h3.resolve_left hd0
            rw [inImJ_jNIter_iff] at h3'
            by_cases hlt : db.val < d
            · exact absurd (h3' b false db (by omega) (by omega)) hne
            · omega
        omega

/-- Pigeonhole principle: no function `f : Nat → Fin n` is injective on `{0, 1, ..., n}`. -/
theorem nat_fin_pigeonhole :
    ∀ (n : Nat) (f : Nat → Fin n), ¬ (∀ a b, a ≤ n → b ≤ n → f a = f b → a = b) := by
  intro n
  induction n with
  | zero => intro f _; exact Fin.elim0 (f 0)
  | succ n ih =>
    intro f hinj
    by_cases hlast : ∃ k, k ≤ n + 1 ∧ f k = Fin.last n
    · rcases hlast with ⟨k, hk, hfk⟩
      let g : Nat → Fin n := fun t =>
        let idx := if t < k then t else t + 1
        if hlt : (f idx).val < n then ⟨(f idx).val, hlt⟩
        else ⟨0, by
          have : (f idx).val < n + 1 := (f idx).isLt
          have hfeq : f idx = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          by_cases ht : t ≤ n
          · have hidx_le : idx ≤ n + 1 := by dsimp [idx]; split <;> omega
            have hidx_eq : idx = k := hinj idx k hidx_le hk (hfeq.trans hfk.symm)
            dsimp [idx] at hidx_eq
            by_cases htk : t < k
            · simp [htk] at hidx_eq; omega
            · simp [htk] at hidx_eq; omega
          · exact Nat.pos_of_ne_zero (by
              intro hn0; subst hn0
              have h0 := (f 0).isLt; have h1 := (f 1).isLt
              have heq : f 0 = f 1 := Fin.ext (by omega)
              have := hinj 0 1 (by omega) (by omega) heq; omega)⟩
      apply ih g
      intro a b ha hb hgab
      have hgval : ∀ t, t ≤ n → (g t).val = (f (if t < k then t else t + 1)).val := by
        intro t ht
        dsimp [g]
        have hidx_le : (if t < k then t else t + 1) ≤ n + 1 := by split <;> omega
        have hne : f (if t < k then t else t + 1) ≠ Fin.last n := by
          intro hfeq
          have hidx := hinj (if t < k then t else t + 1) k hidx_le hk (hfeq.trans hfk.symm)
          by_cases htk : t < k <;> simp [htk] at hidx <;> omega
        have hlt : (f (if t < k then t else t + 1)).val < n := by
          have := (f (if t < k then t else t + 1)).isLt
          have : (f (if t < k then t else t + 1)).val ≠ n := fun h => hne (Fin.ext (by simp [Fin.last]; exact h))
          omega
        simp [hlt]
      have hval := congrArg Fin.val hgab
      rw [hgval a ha, hgval b hb] at hval
      have ha_le : (if a < k then a else a + 1) ≤ n + 1 := by split <;> omega
      have hb_le : (if b < k then b else b + 1) ≤ n + 1 := by split <;> omega
      have hidx := hinj _ _ ha_le hb_le (Fin.ext hval)
      by_cases hak : a < k <;> by_cases hbk : b < k <;> simp [hak, hbk] at hidx <;> omega
    · let g : Nat → Fin n := fun t =>
        if ht : t ≤ n then
          have hne : f t ≠ Fin.last n := fun heq => hlast ⟨t, by omega, heq⟩
          ⟨(f t).val, by
            have := (f t).isLt
            have : (f t).val ≠ n := fun h => hne (Fin.ext (by simp [Fin.last]; exact h))
            omega⟩
        else ⟨0, by
          have := (f 0).isLt
          have hne : f 0 ≠ Fin.last n := fun heq => hlast ⟨0, by omega, heq⟩
          have : (f 0).val ≠ n := fun h => hne (Fin.ext (by simp [Fin.last]; exact h))
          omega⟩
      apply ih g
      intro a b ha hb hgab
      have hval := congrArg Fin.val hgab
      dsimp [g] at hval
      simp only [ha, hb, ↓reduceDIte] at hval
      exact hinj a b (by omega) (by omega) (Fin.ext hval)

/-- Swapping two equal-size blocks preserves `IsStrictStaircase`. -/
theorem strictStaircase_of_blockSwap (μ : K) (u : JVec K ks) (hS : IsStrictStaircase u)
    (b₁ b₂ : Fin r) (heq : ks b₁ = ks b₂) :
    IsStrictStaircase ((jAutBlockSwap (ks := ks) μ b₁ b₂ heq).toFun u) := by
  let ψ := jAutBlockSwap (ks := ks) μ b₁ b₂ heq
  let u2 := ψ.toFun u
  let π : Fin r → Fin r := fun b => if b = b₁ then b₂ else if b = b₂ then b₁ else b
  have hπ_inj : ∀ a c, π a = π c → a = c := by
    intro a c h; dsimp [π] at h
    by_cases ha1 : a = b₁ <;> by_cases ha2 : a = b₂ <;>
    by_cases hc1 : c = b₁ <;> by_cases hc2 : c = b₂ <;> simp_all
  have hπ_ks : ∀ a, ks (π a) = ks a := by
    intro a; dsimp [π]
    by_cases h1 : a = b₁
    · subst h1; simp [heq]
    · by_cases h2 : a = b₂
      · subst h2; simp [h1, heq]
      · simp [h1, h2]
  have hu2_val : ∀ (a : Fin r) (s : Bool) (da : Fin (ks a)),
      u2 a s da = u (π a) s ⟨da.val, by rw [hπ_ks]; exact da.isLt⟩ := by
    intro a s da
    have hcast : ∀ (c1 c2 : Fin r) (hc : c1 = c2) (j : Fin (ks c1)),
        u c1 s j = u c2 s ⟨j.val, by rw [← hc]; exact j.isLt⟩ := by
      intro c1 c2 hc; subst hc; intro j; rfl
    dsimp only [u2, ψ, jAutBlockSwap, mkJordanAut]
    by_cases h1 : a = b₁
    · subst h1
      simp only [↓reduceDIte]
      have hπ1 : π a = b₂ := by simp [π]
      exact hcast b₂ (π a) hπ1.symm ⟨da.val, by omega⟩
    · by_cases h2 : a = b₂
      · subst h2
        simp only [h1, ↓reduceDIte]
        have hπ2 : π a = b₁ := by simp [π, h1]
        exact hcast b₁ (π a) hπ2.symm ⟨da.val, by omega⟩
      · simp only [h1, h2, ↓reduceDIte]
        have hπ3 : π a = a := by simp [π, h1, h2]
        exact hcast a (π a) hπ3.symm da
  change IsStrictStaircase u2
  refine ⟨fun b j => ?_, fun b => ?_, fun a1 a2 d1 d2 hne12 hd1 hd2 hdom => ?_⟩
  · rw [hu2_val]; exact hS.in_W (π b) _
  · cases hS.monomial (π b) with
    | inl h0 => left; intro j; rw [hu2_val]; exact h0 _
    | inr hm =>
      rcases hm with ⟨dm, hdm⟩
      right
      refine ⟨⟨dm.val, by rw [← hπ_ks b]; exact dm.isLt⟩, fun j => ?_⟩
      rw [hu2_val, hdm]
      by_cases hj : j = ⟨dm.val, by rw [← hπ_ks b]; exact dm.isLt⟩
      · subst hj; simp
      · have hne_j : (⟨j.val, by rw [hπ_ks]; exact j.isLt⟩ : Fin (ks (π b))) ≠ dm :=
          fun h => hj (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp [hj, hne_j]
  · rw [hu2_val] at hd1 hd2
    have hne_π : π a1 ≠ π a2 := fun h => hne12 (hπ_inj a1 a2 h)
    have hk1 := hπ_ks a1
    have hk2 := hπ_ks a2
    exact hS.strict (π a1) (π a2) ⟨d1.val, by omega⟩ ⟨d2.val, by omega⟩ hne_π hd1 hd2
      ⟨hdom.1, by dsimp; omega⟩

/-- Two strict staircases `u, v` with the SAME `SameHeightDepth` invariant are `Aut`-equivalent
    via a finite sequence of equal-size block swaps `jAutBlockSwap`! -/
theorem staircase_orbit_of_sameHeightDepth (μ : K) (u v : JVec K ks)
    (hSu : IsStrictStaircase u) (hSv : IsStrictStaircase v)
    (hHD : SameHeightDepth u v) :
    InSameOrbit (jordanPencil K ks μ) u v := by
  have hprefix : ∀ (m : Nat) (hm : m ≤ r),
      ∃ φ : AutPencil (jordanPencil K ks μ),
        IsStrictStaircase (φ.toFun u) ∧
        (∀ b : Fin r, b.val < m → ∀ s j, φ.toFun u b s j = v b s j) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨AutPencil.id _, hSu, fun _ hb => by omega⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨φ1, hS1, hmatch⟩
      let u1 := φ1.toFun u
      have hHD1 : SameHeightDepth u1 v := fun i j =>
        (sameHeightDepth_of_aut φ1 u i j).symm.trans (hHD i j)
      let bm : Fin r := ⟨m, hm⟩
      by_cases heq_bm : ∀ j, u1 bm false j = v bm false j
      · refine ⟨φ1, hS1, fun b hb s j => ?_⟩
        by_cases hbm : b = bm
        · subst hbm; cases s
          · exact heq_bm j
          · rw [hS1.in_W, hSv.in_W]
        · exact hmatch b (by have : b.val ≠ m := fun h => hbm (Fin.ext h); omega) s j
      · by_cases hv_nz : ∃ d : Fin (ks bm), v bm false d ≠ KField.zero
        · rcases hv_nz with ⟨d, hd⟩
          have hv_has : ∃ (b : Fin r) (db : Fin (ks b)), db.val = d.val ∧ ks b - d.val = ks bm - d.val ∧ v b false db ≠ KField.zero :=
            ⟨bm, d, rfl, rfl, hd⟩
          have hhh : ks bm - d.val ≥ 1 := by have := d.isLt; omega
          have hu_has : ∃ (b' : Fin r) (db' : Fin (ks b')), db'.val = d.val ∧ ks b' - d.val = ks bm - d.val ∧ u1 b' false db' ≠ KField.zero := by
            rw [staircase_has_block_iff u1 hS1 d.val (ks bm - d.val) hhh]
            have hiff := (staircase_has_block_iff v hSv d.val (ks bm - d.val) hhh).mp hv_has
            exact ⟨fun h => hiff.1 ((hHD1 _ _).mp h), (hHD1 _ _).mpr hiff.2.1,
                   hiff.2.2.imp id (fun h => (hHD1 _ _).mpr h)⟩
          rcases hu_has with ⟨b', db', hdb', hht', hne'⟩
          have hks_eq : ks bm = ks b' := by have := d.isLt; have := db'.isLt; omega
          have hb'_ge : ¬ (b'.val < m) := by
            intro hlt
            have hv_b' : v b' false db' ≠ KField.zero := by rw [← hmatch b' hlt false db']; exact hne'
            have hneq_b : b' ≠ bm := fun h => by subst h; dsimp [bm] at hlt; omega
            exact hSv.strict b' bm db' d hneq_b hv_b' hd ⟨by omega, by omega⟩
          let ψ := jAutBlockSwap (ks := ks) μ bm b' hks_eq
          have hS2 : IsStrictStaircase ((ψ.comp φ1).toFun u) :=
            strictStaircase_of_blockSwap μ u1 hS1 bm b' hks_eq
          refine ⟨ψ.comp φ1, hS2, fun b hb s j => ?_⟩
          by_cases hbm : b = bm
          · subst hbm; cases s
            · dsimp only [AutPencil.comp, ψ, jAutBlockSwap, mkJordanAut]
              simp only [↓reduceDIte]
              have hu1_b' : ∀ l, u1 b' false l = if l = db' then KField.one else KField.zero := by
                cases hS1.monomial b' with
                | inl h0 => exact absurd (h0 db') hne'
                | inr hm' =>
                  rcases hm' with ⟨dm, hdm⟩
                  have hdm_eq : db' = dm := Classical.byContradiction (fun h => hne' (by have := hdm db'; simp [h] at this; exact this))
                  rw [hdm_eq]; exact hdm
              have hv_bm : ∀ l, v bm false l = if l = d then KField.one else KField.zero := by
                cases hSv.monomial bm with
                | inl h0 => exact absurd (h0 d) hd
                | inr hm' =>
                  rcases hm' with ⟨dm, hdm⟩
                  have hdm_eq : d = dm := Classical.byContradiction (fun h => hd (by have := hdm d; simp [h] at this; exact this))
                  rw [hdm_eq]; exact hdm
              change u1 b' false ⟨j.val, by omega⟩ = v bm false j
              rw [hu1_b' _, hv_bm j]
              by_cases hjd : j = d
              · subst hjd
                have heq : (⟨j.val, by omega⟩ : Fin (ks b')) = db' := Fin.ext (by dsimp; omega)
                simp [heq]
              · have hne_j : (⟨j.val, by omega⟩ : Fin (ks b')) ≠ db' := by
                  intro h; apply hjd; apply Fin.ext
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [hjd, hne_j]
            · rw [hS2.in_W, hSv.in_W]
          · have hlt : b.val < m := by
              have : b.val ≠ m := fun h => hbm (Fin.ext h); omega
            have hneb' : b ≠ b' := fun h => hb'_ge (h ▸ hlt)
            change ψ.toFun u1 b s j = v b s j
            have hfix : ψ.toFun u1 b s j = u1 b s j := by
              dsimp only [ψ, jAutBlockSwap, mkJordanAut]; simp [hbm, hneb']
            rw [hfix]; exact hmatch b hlt s j
        · have hu1_nz : ∃ d : Fin (ks bm), u1 bm false d ≠ KField.zero := by
            apply Classical.byContradiction; intro h
            apply heq_bm; intro j
            have h1 : u1 bm false j = KField.zero := Classical.byContradiction (fun hj => h ⟨j, hj⟩)
            have h2 : v bm false j = KField.zero := Classical.byContradiction (fun hj => hv_nz ⟨j, hj⟩)
            rw [h1, h2]
          have hex_zero : ∃ b' : Fin r, b'.val > m ∧ ks b' = ks bm ∧ ∀ j, u1 b' false j = KField.zero := by
            have hstep : ∀ (b : Fin r), b.val ≥ m → ks b = ks bm →
                (∃ d : Fin (ks b), u1 b false d ≠ KField.zero) →
                ∃ b_next : Fin r, b_next.val > m ∧ ks b_next = ks bm ∧
                  ∃ (d1 : Fin (ks b)) (d2 : Fin (ks b_next)),
                    d1.val = d2.val ∧ u1 b false d1 ≠ KField.zero ∧ v b_next false d2 ≠ KField.zero := by
              intro b hge hksb ⟨d1, hd1⟩
              have hu_has : ∃ (bx : Fin r) (db : Fin (ks bx)), db.val = d1.val ∧ ks bx - d1.val = ks b - d1.val ∧ u1 bx false db ≠ KField.zero :=
                ⟨b, d1, rfl, rfl, hd1⟩
              have hhh : ks b - d1.val ≥ 1 := by have := d1.isLt; omega
              have hv_has : ∃ (b2 : Fin r) (d2 : Fin (ks b2)), d2.val = d1.val ∧ ks b2 - d1.val = ks b - d1.val ∧ v b2 false d2 ≠ KField.zero := by
                rw [staircase_has_block_iff v hSv d1.val (ks b - d1.val) hhh]
                have hiff := (staircase_has_block_iff u1 hS1 d1.val (ks b - d1.val) hhh).mp hu_has
                exact ⟨fun h => hiff.1 ((hHD1 _ _).mpr h), (hHD1 _ _).mp hiff.2.1,
                       hiff.2.2.imp id (fun h => (hHD1 _ _).mp h)⟩
              rcases hv_has with ⟨b2, d2, hd2_eq, hht2, hne2⟩
              have hks2 : ks b2 = ks bm := by have := d1.isLt; have := d2.isLt; omega
              have hb2_ne_bm : b2 ≠ bm := fun h => by subst h; exact hv_nz ⟨d2, hne2⟩
              have hb2_ge : ¬ (b2.val < m) := by
                intro hlt
                have hu_b2 : u1 b2 false d2 ≠ KField.zero := by
                  change φ1.toFun u b2 false d2 ≠ KField.zero
                  rw [hmatch b2 hlt false d2]; exact hne2
                have hneq : b2 ≠ b := fun h => by subst h; omega
                exact hS1.strict b2 b d2 d1 hneq hu_b2 hd1 ⟨by omega, by omega⟩
              have hb2_gt : b2.val > m := by
                have : b2.val ≠ m := fun h => hb2_ne_bm (Fin.ext h)
                omega
              exact ⟨b2, hb2_gt, hks2, d1, d2, hd2_eq.symm, hd1, hne2⟩
            apply Classical.byContradiction; intro hno
            have hall_nz : ∀ b' : Fin r, b'.val > m → ks b' = ks bm →
                ∃ d : Fin (ks b'), u1 b' false d ≠ KField.zero := by
              intro b' hgt hks'
              apply Classical.byContradiction; intro h0
              apply hno; refine ⟨b', hgt, hks', fun j => Classical.byContradiction (fun hj => h0 ⟨j, hj⟩)⟩
            let Node := { b : Fin r // b.val ≥ m ∧ ks b = ks bm ∧ ∃ d, u1 b false d ≠ KField.zero }
            let nextB : Node → Node := fun ⟨b, hge, hksb, hnz⟩ =>
              let b2 := Classical.choose (hstep b hge hksb hnz)
              let h2 := Classical.choose_spec (hstep b hge hksb hnz)
              ⟨b2, by omega, h2.2.1, hall_nz b2 h2.1 h2.2.1⟩
            let seq : Nat → Node := fun n =>
              Nat.rec ⟨bm, Nat.le_refl m, rfl, hu1_nz⟩ (fun _ acc => nextB acc) n
            have hnext_inj : ∀ (x y : Node), (nextB x).1 = (nextB y).1 → x.1 = y.1 := by
              intro ⟨bx, hge_x, hks_x, hnz_x⟩ ⟨by_, hge_y, hks_y, hnz_y⟩ heq
              dsimp only [nextB] at heq
              generalize hb2x : Classical.choose (hstep bx hge_x hks_x hnz_x) = b2x at heq
              generalize hb2y : Classical.choose (hstep by_ hge_y hks_y hnz_y) = b2y at heq
              have hx_spec := Classical.choose_spec (hstep bx hge_x hks_x hnz_x)
              have hy_spec := Classical.choose_spec (hstep by_ hge_y hks_y hnz_y)
              rw [hb2x] at hx_spec
              rw [hb2y] at hy_spec
              subst heq
              rcases hx_spec.2.2 with ⟨dx1, dx2, hdx_eq, hdx1, hdx2⟩
              rcases hy_spec.2.2 with ⟨dy1, dy2, hdy_eq, hdy1, hdy2⟩
              have hd2_val : dx2.val = dy2.val := by
                cases hSv.monomial b2x with
                | inl h0 => exact absurd (h0 dx2) hdx2
                | inr hm' =>
                  rcases hm' with ⟨dm, hdm⟩
                  have h1 : dx2 = dm := Classical.byContradiction (fun h => hdx2 (by have := hdm dx2; simp [h] at this; exact this))
                  have h2 : dy2 = dm := Classical.byContradiction (fun h => hdy2 (by have := hdm dy2; simp [h] at this; exact this))
                  rw [h1, h2]
              apply Classical.byContradiction; intro hneq
              exact hS1.strict bx by_ dx1 dy1 hneq hdx1 hdy1 ⟨by omega, by omega⟩
            have hnext_ne_bm : ∀ (x : Node), (nextB x).1 ≠ bm := by
              intro ⟨bx, hge_x, hks_x, hnz_x⟩ h
              have hgt := (Classical.choose_spec (hstep bx hge_x hks_x hnz_x)).1
              have := congrArg Fin.val h; dsimp [nextB, bm] at this; omega
            have hseq_inj : ∀ a b, (seq a).1 = (seq b).1 → a = b := by
              intro a
              induction a with
              | zero =>
                intro b h
                cases b with
                | zero => rfl
                | succ b => exact absurd h.symm (hnext_ne_bm (seq b))
              | succ a ih =>
                intro b h
                cases b with
                | zero => exact absurd h (hnext_ne_bm (seq a))
                | succ b => congr 1; exact ih b (hnext_inj (seq a) (seq b) h)
            exact nat_fin_pigeonhole r (fun t => (seq t).1) (fun a b _ _ h => hseq_inj a b h)
          rcases hex_zero with ⟨b', hb'_gt, hks_eq, hu1_b'0⟩
          let ψ := jAutBlockSwap (ks := ks) μ bm b' hks_eq.symm
          have hS2 : IsStrictStaircase ((ψ.comp φ1).toFun u) :=
            strictStaircase_of_blockSwap μ u1 hS1 bm b' hks_eq.symm
          refine ⟨ψ.comp φ1, hS2, fun b hb s j => ?_⟩
          by_cases hbm : b = bm
          · subst hbm; cases s
            · dsimp only [AutPencil.comp, ψ, jAutBlockSwap, mkJordanAut]
              simp only [↓reduceDIte]
              change u1 b' false ⟨j.val, by omega⟩ = v bm false j
              have hv0 : v bm false j = KField.zero :=
                Classical.byContradiction (fun hj => hv_nz ⟨j, hj⟩)
              rw [hu1_b'0, hv0]
            · rw [hS2.in_W, hSv.in_W]
          · have hlt : b.val < m := by
              have : b.val ≠ m := fun h => hbm (Fin.ext h); omega
            have hneb' : b ≠ b' := fun h => by subst h; omega
            change ψ.toFun u1 b s j = v b s j
            have hfix : ψ.toFun u1 b s j = u1 b s j := by
              dsimp only [ψ, jAutBlockSwap, mkJordanAut]; simp [hbm, hneb']
            rw [hfix]; exact hmatch b hlt s j
  rcases hprefix r (Nat.le_refl r) with ⟨φ, _, hmatch⟩
  refine ⟨φ, ?_⟩
  funext b s j; exact hmatch b b.isLt s j

/-- **MAIN THEOREM (Problem 5.2, Part 1 — Single-Eigenvalue Pure Jordan Pencils)**:
    Two vectors `u, v ∈ V_J(μ)` lie in the same `Aut(V_J(μ), J)`-orbit IF AND ONLY IF
    they have the same height-depth invariant `∀ i j, N^i u ∈ im(N^j) ↔ N^i v ∈ im(N^j)`! -/
theorem jordan_single_orbit_iff (μ : K) (u v : JVec K ks) :
    InSameOrbit (jordanPencil K ks μ) u v ↔ SameHeightDepth u v := by
  constructor
  · rintro ⟨φ, rfl⟩; exact sameHeightDepth_of_aut φ u
  · intro hHD
    rcases j_staircase_reduce μ u with ⟨φu, hSu⟩
    rcases j_staircase_reduce μ v with ⟨φv, hSv⟩
    have hHD' : SameHeightDepth (φu.toFun u) (φv.toFun v) := fun i j =>
      (sameHeightDepth_of_aut φu u i j).symm.trans ((hHD i j).trans (sameHeightDepth_of_aut φv v i j))
    rcases staircase_orbit_of_sameHeightDepth μ (φu.toFun u) (φv.toFun v) hSu hSv hHD' with ⟨ψ, hψ⟩
    exact InSameOrbit.trans ⟨ψ.comp φu, hψ⟩ (InSameOrbit.symm ⟨φv, rfl⟩)

/-! ### Complete Classification of `Aut(V_J(μ), J)`-Invariant Subspaces (Fixed Points on Grassmannians) -/

/-- A subspace `U ⊆ V_J(μ)` is hyperinvariant for `N` iff whenever `u ∈ U` and `w` is dominated
    by `u` in height-depth (`∀ i j, N^i u ∈ im(N^j) → N^i w ∈ im(N^j)`), we have `w ∈ U`.
    Equivalently, `U` is a sum of subspaces of the form `ker(N^h) ∩ im(N^d)`. -/
def IsHyperinvariant (U : JVec K ks → Prop) : Prop :=
  IsSubspace K (JVec K ks) U ∧
  ∀ u, U u → ∀ w, (∀ i j, InImJ j (jNIter i u) → InImJ j (jNIter i w)) → U w

/-- **MAIN THEOREM (Problem 5.2, Part 2 — Single-Eigenvalue Pure Jordan Pencils)**:
    Over any field `K` with `1 + 1 ≠ 0`, a subspace `U ⊆ V_J(μ)` is `Aut(V_J(μ), J)`-invariant
    (a fixed point of `Aut(V_J(μ), J)` on the Grassmannian) IF AND ONLY IF `U` is hyperinvariant
    for `N` (equivalently, a sum of subspaces `ker(N^h) ∩ im(N^d)`)! -/
theorem jordan_single_invariant_subspace_iff
    (htwo : (KField.one : K) +ₖ KField.one ≠ KField.zero)
    (μ : K) (U : JVec K ks → Prop) :
    IsAutInvariant (jordanPencil K ks μ) U ↔ IsHyperinvariant U := by
  constructor
  · rintro ⟨hsub, hinv⟩
    refine ⟨hsub, fun u hu w hdom => ?_⟩
    -- Reduce u to strict staircase u' ∈ U (via φ ∈ Aut)
    rcases j_staircase_reduce μ u with ⟨φ, hSu⟩
    let u' := φ.toFun u
    have hu' : U u' := hinv φ u hu
    have hdom' : ∀ i j, InImJ j (jNIter i u') → InImJ j (jNIter i w) := fun i j h =>
      hdom i j ((sameHeightDepth_of_aut φ u i j).mpr h)
    -- Helper 1: for every nonzero block (b₀, d₀) of u', the single basis vector je b₀ false d₀ is in U!
    have hisolate : ∀ (b₀ : Fin r) (d₀ : Fin (ks b₀)),
        u' b₀ false d₀ ≠ KField.zero → U (je b₀ false d₀) := by
      intro b₀ d₀ hd0
      -- Apply diagonal scaling (-1) on block b₀ (leaves all other blocks fixed!):
      let pneg : Fin (ks b₀) → K := fun j => if j.val = 0 then ⊝(KField.one : K) else KField.zero
      have hpneg_inv : ∀ (x : Fin (ks b₀) → K) j, polyConv pneg (polyConv pneg x) j = x j := by
        have h1 : ∀ (x : Fin (ks b₀) → K) j, polyConv pneg x j = ⊝(x j) := by
          intro x j; unfold polyConv
          have hc : finSum (ks b₀) (fun s => if h : s.val ≤ j.val then pneg ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) =
              finSum (ks b₀) (fun s => if s = j then ⊝(x j) else KField.zero) := by
            apply finSum_congr; intro s
            by_cases hsj : s = j
            · subst hsj; simp [pneg, kneg_mul, KField.one_mul]
            · by_cases hle : s.val ≤ j.val
              · have hne : j.val - s.val ≠ 0 := by have : s.val ≠ j.val := fun h => hsj (Fin.ext h); omega
                simp [hle, hsj, pneg, hne, kzero_mul]
              · simp [hle, hsj]
          rw [hc, finSum_single]
        intro x j; rw [h1, h1, kneg_neg]
      let ψ := jAutUnitScale (ks := ks) μ b₀ pneg pneg hpneg_inv hpneg_inv
      have hψu' : U (ψ.toFun u') := hinv ψ u' hu'
      -- u' - ψ(u') = 2 * je b₀ false d₀!
      have hdiff : U (jvadd u' (jvsmul (⊝(KField.one : K)) (ψ.toFun u'))) :=
        hsub.add_mem _ _ hu' (hsub.smul_mem _ _ hψu')
      have hscal := hsub.smul_mem (KField.inv ((KField.one : K) +ₖ KField.one)) _ hdiff
      have heq : jvsmul (KField.inv ((KField.one : K) +ₖ KField.one))
          (jvadd u' (jvsmul (⊝(KField.one : K)) (ψ.toFun u'))) = je b₀ false d₀ := by
        have hp1 : ∀ (x : Fin (ks b₀) → K) j, polyConv pneg x j = ⊝(x j) := by
          intro x j; unfold polyConv
          have hc : finSum (ks b₀) (fun s => if h : s.val ≤ j.val then pneg ⟨j.val - s.val, by omega⟩ *ₖ x s else KField.zero) =
              finSum (ks b₀) (fun s => if s = j then ⊝(x j) else KField.zero) := by
            apply finSum_congr; intro s
            by_cases hsj : s = j
            · subst hsj; simp [pneg, kneg_mul, KField.one_mul]
            · by_cases hle : s.val ≤ j.val
              · have hne : j.val - s.val ≠ 0 := by have : s.val ≠ j.val := fun h => hsj (Fin.ext h); omega
                simp [hle, hsj, pneg, hne, kzero_mul]
              · simp [hle, hsj]
          rw [hc, finSum_single]
        have hu'_b0 : ∀ j, u' b₀ false j = if j = d₀ then KField.one else KField.zero := by
          cases hSu.monomial b₀ with
          | inl h0 => exact absurd (h0 d₀) hd0
          | inr hm =>
            rcases hm with ⟨dm, hdm⟩
            have heqd : d₀ = dm := Classical.byContradiction (fun h => hd0 (by have := hdm d₀; simp [h] at this; exact this))
            rw [heqd]; exact hdm
        funext b s j
        unfold jvsmul jvadd je
        by_cases hb : b = b₀
        · subst hb
          cases s with
          | true =>
            simp only [↓reduceDIte, Bool.true_eq_false, false_and, ↓reduceIte]
            dsimp only [ψ, jAutUnitScale, mkJordanAut]
            have hW' : u' b true j = KField.zero := hSu.in_W b j
            simp only [↓reduceDIte, ↓reduceIte, hp1, hW', kneg_zero, kmul_zero, kadd_zero]
          | false =>
            simp only [↓reduceDIte, true_and]
            dsimp only [ψ, jAutUnitScale, mkJordanAut]
            simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hp1, kneg_mul_neg, KField.one_mul, hu'_b0]
            by_cases hjd : j = d₀
            · subst hjd; simp only [↓reduceIte]; exact kinv_mul_cancel htwo
            · have hne : j.val ≠ d₀.val := fun h => hjd (Fin.ext h)
              simp [hjd, hne, kadd_zero, kmul_zero]
        · simp only [hb, ↓reduceDIte]
          dsimp only [ψ, jAutUnitScale, mkJordanAut]
          simp only [hb, ↓reduceDIte, kneg_mul, KField.one_mul, kadd_right_neg, kmul_zero]
      rw [← heq]; exact hscal
    -- Helper 2: if je b₀ false d₀ ∈ U, then EVERY je b s j with d₀ ≤ j ∧ ks b - j ≤ ks b₀ - d₀ is in U!
    have hgen : ∀ (b₀ : Fin r) (d₀ : Fin (ks b₀)), U (je b₀ false d₀) →
        ∀ (b : Fin r) (s : Bool) (j : Fin (ks b)),
          d₀.val ≤ j.val → ks b - j.val ≤ ks b₀ - d₀.val → U (je b s j) := by
      intro b₀ d₀ hmem b s j hle hht
      -- First prove for s = false:
      have hfalse : U (je b false j) := by
        by_cases hb : b = b₀
        · subst hb
          by_cases hjd : j = d₀
          · subst hjd; exact hmem
          · -- j.val > d₀.val: apply unit scaling (1 + t^{j - d₀}) on block b₀!
            have hgt : d₀.val < j.val := by have : j.val ≠ d₀.val := fun h => hjd (Fin.ext h); omega
            let p : Fin (ks b) → K := fun m =>
              if m.val = 0 ∨ m.val = j.val - d₀.val then KField.one else KField.zero
            have hkpos : ks b > 0 := by omega
            have hp0 : p ⟨0, hkpos⟩ ≠ KField.zero := by simp [p, KField.zero_ne_one.symm]
            rcases polyConv_unit_inv hkpos p hp0 with ⟨q, hpq, hqp⟩
            let ψ := jAutUnitScale (ks := ks) μ b p q hpq hqp
            have hψmem : U (ψ.toFun (je b false d₀)) := hinv ψ _ hmem
            have hdiff := hsub.add_mem _ _ hψmem (hsub.smul_mem (⊝(KField.one : K)) _ hmem)
            have heq : jvadd (ψ.toFun (je b false d₀)) (jvsmul (⊝(KField.one : K)) (je b false d₀)) = je b false j := by
              funext b' s' l
              unfold jvadd jvsmul
              by_cases hb' : b' = b
              · subst hb'
                cases s' with
                | true =>
                  dsimp only [ψ, jAutUnitScale, mkJordanAut, je]
                  simp only [↓reduceDIte, ↓reduceIte, Bool.true_eq_false, false_and, kmul_zero, kadd_zero]
                  unfold polyConv; apply finSum_eq_zero; intro t
                  by_cases ht : t.val ≤ l.val <;> simp [ht, kmul_zero]
                | false =>
                  dsimp only [ψ, jAutUnitScale, mkJordanAut, je]
                  simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, true_and]
                  have hconv : polyConv p (fun t => if t.val = d₀.val then KField.one else KField.zero) l =
                      if l.val = d₀.val ∨ l.val = j.val then KField.one else KField.zero := by
                    unfold polyConv
                    have h1 : finSum (ks b') (fun t => if h : t.val ≤ l.val then
                        p ⟨l.val - t.val, by omega⟩ *ₖ (if t.val = d₀.val then KField.one else KField.zero) else KField.zero) =
                        finSum (ks b') (fun t => if t = d₀ then
                          (if l.val = d₀.val ∨ l.val = j.val then KField.one else KField.zero) else KField.zero) := by
                      apply finSum_congr; intro t
                      by_cases htd : t = d₀
                      · rw [htd]
                        simp only [↓reduceIte]
                        by_cases hle' : d₀.val ≤ l.val
                        · simp only [hle', ↓reduceDIte, kmul_one, p]
                          have hiff : (l.val - d₀.val = 0 ∨ l.val - d₀.val = j.val - d₀.val) ↔ (l.val = d₀.val ∨ l.val = j.val) := by omega
                          by_cases hc : l.val = d₀.val ∨ l.val = j.val
                          · simp [hiff.mpr hc, hc]
                          · simp [show ¬ (l.val - d₀.val = 0 ∨ l.val - d₀.val = j.val - d₀.val) from fun h => hc (hiff.mp h), hc]
                        · have hnc : ¬ (l.val = d₀.val ∨ l.val = j.val) := by omega
                          simp [hle', hnc]
                      · have hne : t.val ≠ d₀.val := fun h => htd (Fin.ext h)
                        by_cases hle' : t.val ≤ l.val <;> simp [hle', htd, hne, kmul_zero]
                    rw [h1, finSum_single]
                  rw [hconv]
                  by_cases hld : l.val = d₀.val
                  · have hne_j : l.val ≠ j.val := by omega
                    have hA : (if l.val = d₀.val ∨ l.val = j.val then (KField.one : K) else KField.zero) = KField.one := by
                      simp [Or.inl hld]
                    have hB : (if l.val = d₀.val then (KField.one : K) else KField.zero) = KField.one := by simp [hld]
                    have hC : (if l.val = j.val then (KField.one : K) else KField.zero) = KField.zero := by simp [hne_j]
                    rw [hA, hB, hC, kneg_mul, KField.one_mul, kadd_right_neg]
                  · by_cases hlj : l.val = j.val
                    · have hA : (if l.val = d₀.val ∨ l.val = j.val then (KField.one : K) else KField.zero) = KField.one := by
                        simp [Or.inr hlj]
                      have hB : (if l.val = d₀.val then (KField.one : K) else KField.zero) = KField.zero := by simp [hld]
                      have hC : (if l.val = j.val then (KField.one : K) else KField.zero) = KField.one := by simp [hlj]
                      rw [hA, hB, hC, kmul_zero, kadd_zero]
                    · have hnor : ¬ (l.val = d₀.val ∨ l.val = j.val) := fun h => h.elim hld hlj
                      have hA : (if l.val = d₀.val ∨ l.val = j.val then (KField.one : K) else KField.zero) = KField.zero := by
                        simp [hnor]
                      have hB : (if l.val = d₀.val then (KField.one : K) else KField.zero) = KField.zero := by simp [hld]
                      have hC : (if l.val = j.val then (KField.one : K) else KField.zero) = KField.zero := by simp [hlj]
                      rw [hA, hB, hC, kmul_zero, kadd_zero]
              · dsimp only [ψ, jAutUnitScale, mkJordanAut, je]
                simp [hb', kmul_zero, kadd_zero]
            rw [← heq]; exact hdiff
        · -- b ≠ b₀: apply jAutTransv b₀ b (j - d₀) 1!
          have hdom_tr : ks b ≤ ks b₀ + (j.val - d₀.val) := by omega
          let ψ := jAutTransv (ks := ks) μ b₀ b (fun h => hb h.symm) (j.val - d₀.val) hdom_tr KField.one
          have hψmem : U (ψ.toFun (je b₀ false d₀)) := hinv ψ _ hmem
          have hdiff := hsub.add_mem _ _ hψmem (hsub.smul_mem (⊝(KField.one : K)) _ hmem)
          have heq : jvadd (ψ.toFun (je b₀ false d₀)) (jvsmul (⊝(KField.one : K)) (je b₀ false d₀)) = je b false j := by
            funext b' s' l
            unfold jvadd jvsmul
            by_cases hb' : b' = b
            · subst hb'
              cases s' with
              | true =>
                dsimp only [ψ, jAutTransv, mkJordanAut, je]
                simp [hb, kmul_zero, kadd_zero]
              | false =>
                dsimp only [ψ, jAutTransv, mkJordanAut, je]
                simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hb, KField.zero_add, kmul_zero, kadd_zero, true_and]
                by_cases hle' : j.val - d₀.val ≤ l.val
                · simp only [hle', ↓reduceDIte, KField.one_mul]
                  have hiff : l.val - (j.val - d₀.val) = d₀.val ↔ l.val = j.val := by omega
                  by_cases hlj : l.val = j.val
                  · have h1 : (if l.val - (j.val - d₀.val) = d₀.val then (KField.one : K) else KField.zero) = KField.one := by
                      simp [hiff.mpr hlj]
                    have h2 : (if l.val = j.val then (KField.one : K) else KField.zero) = KField.one := by simp [hlj]
                    rw [h1, h2]
                  · have h1 : (if l.val - (j.val - d₀.val) = d₀.val then (KField.one : K) else KField.zero) = KField.zero := by
                      simp [show l.val - (j.val - d₀.val) ≠ d₀.val from fun h => hlj (hiff.mp h)]
                    have h2 : (if l.val = j.val then (KField.one : K) else KField.zero) = KField.zero := by simp [hlj]
                    rw [h1, h2]
                · have hne : l.val ≠ j.val := by omega
                  simp [hle', hne]
            · by_cases hb0' : b' = b₀
              · subst hb0'
                cases s' with
                | true =>
                  dsimp only [ψ, jAutTransv, mkJordanAut, je]
                  by_cases hle' : ks b' + (j.val - d₀.val) - ks b ≤ l.val <;>
                    simp [hb', hle', kmul_zero, kneg_zero, kadd_zero]
                | false =>
                  dsimp only [ψ, jAutTransv, mkJordanAut, je]
                  simp [hb', kneg_mul, KField.one_mul, kadd_right_neg]
              · dsimp only [ψ, jAutTransv, mkJordanAut, je]
                simp [hb', hb0', kmul_zero, kadd_zero]
          rw [← heq]; exact hdiff
      -- Now handle s = false or s = true (via jAutSwap b!):
      cases s with
      | false => exact hfalse
      | true =>
        have hsw := hinv (jAutSwap μ b) _ hfalse
        have hneg := hsub.smul_mem (⊝(KField.one : K)) _ hsw
        have heq : jvsmul (⊝(KField.one : K)) ((jAutSwap μ b).toFun (je b false j)) = je b true j := by
          funext b' s' l
          unfold jvsmul je
          dsimp only [jAutSwap, mkJordanAut]
          by_cases hb' : b' = b
          · subst hb'; cases s' <;> simp [kneg_mul, kneg_neg, KField.one_mul, kmul_zero, kneg_zero]
          · simp [hb', kmul_zero]
        rw [← heq]; exact hneg
    -- Helper 3: every nonzero coordinate (b, s, j) of w has a dominating nonzero block (b₀, d₀) of u', hence je b s j ∈ U!
    have hcoord_mem : ∀ (b : Fin r) (s : Bool) (j : Fin (ks b)), w b s j ≠ KField.zero → U (je b s j) := by
      intro b s j hne
      -- Since w b s j ≠ 0, ¬ InImJ (j + (ks b - j)) (jNIter (ks b - j - 1) w) = ¬ InImJ (ks b) (jNIter (ks b - j - 1) w)!
      have hnotw : ¬ InImJ (ks b) (jNIter (ks b - j.val - 1) w) := by
        rw [inImJ_jNIter_iff]; intro hall
        exact hne (hall b s j (by omega) (by omega))
      have hnotu : ¬ InImJ (ks b) (jNIter (ks b - j.val - 1) u') := fun hu_im => hnotw (hdom' _ _ hu_im)
      rw [inImJ_jNIter_iff] at hnotu
      have hex : ∃ (b₀ : Fin r) (d₀ : Fin (ks b₀)),
          d₀.val + (ks b - j.val - 1) < ks b ∧ d₀.val + (ks b - j.val - 1) < ks b₀ ∧
          u' b₀ false d₀ ≠ KField.zero := by
        apply Classical.byContradiction; intro h
        apply hnotu; intro b₀ s₀ d₀ h1 h2
        cases s₀ with
        | true => exact hSu.in_W b₀ d₀
        | false => exact Classical.byContradiction (fun hne0 => h ⟨b₀, d₀, h1, h2, hne0⟩)
      rcases hex with ⟨b₀, d₀, h1, h2, hne0⟩
      exact hgen b₀ d₀ (hisolate b₀ d₀ hne0) b s j (by omega) (by omega)
    -- Helper 4: w is a finite linear combination of { je b s j | w b s j ≠ 0 }, hence w ∈ U!
    have hsum_mem : ∀ (n : Nat) (f : Fin n → JVec K ks),
        (∀ i, U (f i)) → U (fun b s j => finSum n (fun i => f i b s j)) := by
      intro n f hf
      induction n with
      | zero => exact hsub.zero_mem
      | succ n ih =>
        have hsp : (fun b s j => finSum (n + 1) (fun i => f i b s j)) =
            jvadd (fun b s j => finSum n (fun i => f i.castSucc b s j)) (f (Fin.last n)) := rfl
        rw [hsp]
        exact hsub.add_mem _ _ (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))
    have hw_block : ∀ (b : Fin r) (s : Bool),
        U (fun b' s' j' => if h : b' = b ∧ s' = s then w b s (h.1 ▸ j') else KField.zero) := by
      intro b s
      have heq : (fun b' s' j' => if h : b' = b ∧ s' = s then w b s (h.1 ▸ j') else KField.zero) =
          (fun b' s' j' => finSum (ks b) (fun l => (jvsmul (w b s l) (je b s l)) b' s' j')) := by
        funext b' s' j'
        by_cases hbs : b' = b ∧ s' = s
        · rcases hbs with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceDIte]
          symm
          have h1 : finSum (ks b') (fun l => (jvsmul (w b' s' l) (je b' s' l)) b' s' j') =
              finSum (ks b') (fun l => if l = j' then w b' s' j' else KField.zero) := by
            apply finSum_congr; intro l
            unfold jvsmul je
            by_cases hlj : l = j'
            · subst hlj; simp [kmul_one]
            · have hne : j'.val ≠ l.val := fun h => hlj (Fin.ext h.symm)
              simp [hlj, hne, kmul_zero]
          rw [h1, finSum_single]
        · simp only [hbs, ↓reduceDIte]
          symm; apply finSum_eq_zero; intro l
          unfold jvsmul je
          by_cases hb' : b' = b
          · subst hb'
            have hs' : s' ≠ s := fun h => hbs ⟨rfl, h⟩
            simp [hs', kmul_zero]
          · simp [hb', kmul_zero]
      rw [heq]
      apply hsum_mem (ks b) (fun l => jvsmul (w b s l) (je b s l))
      intro l
      by_cases h0 : w b s l = KField.zero
      · have hz : jvsmul (w b s l) (je b s l) = jvzero := by
          funext b' s' j'; unfold jvsmul jvzero; rw [h0, kzero_mul]
        rw [hz]; exact hsub.zero_mem
      · exact hsub.smul_mem (w b s l) (je b s l) (hcoord_mem b s l h0)
    have hw_eq : w = (fun b' s' j' => finSum r (fun b =>
        (jvadd (fun b'' s'' j'' => if h : b'' = b ∧ s'' = false then w b false (h.1 ▸ j'') else KField.zero)
               (fun b'' s'' j'' => if h : b'' = b ∧ s'' = true then w b true (h.1 ▸ j'') else KField.zero)) b' s' j')) := by
      funext b' s' j'
      symm
      have h1 : finSum r (fun b =>
          (jvadd (fun b'' s'' j'' => if h : b'' = b ∧ s'' = false then w b false (h.1 ▸ j'') else KField.zero)
                 (fun b'' s'' j'' => if h : b'' = b ∧ s'' = true then w b true (h.1 ▸ j'') else KField.zero)) b' s' j') =
          finSum r (fun b => if b = b' then w b' s' j' else KField.zero) := by
        apply finSum_congr; intro b
        unfold jvadd
        by_cases hbb : b = b'
        · subst hbb; cases s' <;> simp [kadd_zero, KField.zero_add]
        · have hne : b' ≠ b := fun h => hbb h.symm
          simp [hbb, hne, kadd_zero]
      rw [h1, finSum_single]
    rw [hw_eq]
    apply hsum_mem r
    intro b
    exact hsub.add_mem _ _ (hw_block b false) (hw_block b true)
  · rintro ⟨hsub, hhyp⟩
    refine ⟨hsub, fun φ u hu => ?_⟩
    exact hhyp u hu (φ.toFun u) (fun i j h => (sameHeightDepth_of_aut φ u i j).mp h)

end SingleJordan

/-! ### Multi-Eigenvalue Pure Jordan Bi-Poisson Spaces -/

section MultiJordan
variable {K : Type} [KField K] {s : Nat} {rs : Fin s → Nat} {ks : (α : Fin s) → Fin (rs α) → Nat}

/-- Vector space of a multi-eigenvalue pure Jordan bi-Poisson pencil
    `V_J = ⨁_{α : Fin s} V_J(μ_α)`. -/
abbrev MJVec (K : Type) {s : Nat} {rs : Fin s → Nat} (ks : (α : Fin s) → Fin (rs α) → Nat) : Type :=
  (α : Fin s) → JVec K (ks α)

def mjvzero : MJVec K ks := fun _ => jvzero
def mjvadd (u v : MJVec K ks) : MJVec K ks := fun α => jvadd (u α) (v α)
def mjvsmul (c : K) (u : MJVec K ks) : MJVec K ks := fun α => jvsmul c (u α)

instance instMJVecSpace : KVecSpace K (MJVec K ks) where
  vzero := mjvzero
  vadd := mjvadd
  vsmul := mjvsmul
  vadd_assoc := fun _ _ _ => by funext α b sd j; exact KField.add_assoc _ _ _
  vadd_comm := fun _ _ => by funext α b sd j; exact KField.add_comm _ _
  vzero_add := fun _ => by funext α b sd j; exact KField.zero_add _
  one_vsmul := fun _ => by funext α b sd j; exact KField.one_mul _
  vsmul_assoc := fun _ _ _ => by funext α b sd j; exact (KField.mul_assoc _ _ _).symm
  vsmul_add := fun _ _ _ => by funext α b sd j; exact KField.left_distrib _ _ _
  add_vsmul := fun _ _ _ => by funext α b sd j; exact kright_distrib _ _ _
  zero_vsmul := fun _ => by funext α b sd j; exact kzero_mul _

def mjFormA (u v : MJVec K ks) : K :=
  finSum s (fun α => jFormA (u α) (v α))

def mjFormB (μ : Fin s → K) (u v : MJVec K ks) : K :=
  finSum s (fun α => jFormB (μ α) (u α) (v α))

def multiJordanPencil (K : Type) [KField K] {s : Nat} {rs : Fin s → Nat}
    (μ : Fin s → K) (ks : (α : Fin s) → Fin (rs α) → Nat) :
    BiPoissonPencil K (MJVec K ks) where
  A := mjFormA
  B := mjFormB μ
  A_add_left := fun u v w => by
    change finSum s (fun α => jFormA (jvadd (u α) (v α)) (w α)) = _
    unfold mjFormA; rw [← finSum_add]; apply finSum_congr; intro α; exact jFormA_add_left _ _ _
  A_smul_left := fun c u v => by
    change finSum s (fun α => jFormA (jvsmul c (u α)) (v α)) = _
    unfold mjFormA; rw [← finSum_mul_left]; apply finSum_congr; intro α; exact jFormA_smul_left _ _ _
  A_skew := fun u v => by
    unfold mjFormA; rw [← finSum_neg]; apply finSum_congr; intro α; exact jFormA_skew _ _
  B_add_left := fun u v w => by
    change finSum s (fun α => jFormB (μ α) (jvadd (u α) (v α)) (w α)) = _
    unfold mjFormB; rw [← finSum_add]; apply finSum_congr; intro α
    exact (jordanPencil K (ks α) (μ α)).B_add_left (u α) (v α) (w α)
  B_smul_left := fun c u v => by
    change finSum s (fun α => jFormB (μ α) (jvsmul c (u α)) (v α)) = _
    unfold mjFormB; rw [← finSum_mul_left]; apply finSum_congr; intro α
    exact (jordanPencil K (ks α) (μ α)).B_smul_left c (u α) (v α)
  B_skew := fun u v => by
    unfold mjFormB; rw [← finSum_neg]; apply finSum_congr; intro α
    exact (jordanPencil K (ks α) (μ α)).B_skew (u α) (v α)

/-- Canonical embedding of the `α`-th generalized eigenspace `V_J(μ_α)` into `MJVec K ks`. -/
def mjEmbed (α : Fin s) (x : JVec K (ks α)) : MJVec K ks :=
  fun β => if h : β = α then h ▸ x else jvzero

/-- Recursion operator `P = A⁻¹ B` on `MJVec K ks`: `(P u) α = μ_α • u_α + N_α(u_α)`. -/
def mjP (μ : Fin s → K) (u : MJVec K ks) : MJVec K ks :=
  fun α => jvadd (jvsmul (μ α) (u α)) (jN (u α))

theorem mjFormA_mjP (μ : Fin s → K) (u v : MJVec K ks) :
    mjFormA (mjP μ u) v = mjFormB μ u v := by
  unfold mjFormA mjFormB mjP jFormB
  apply finSum_congr; intro α
  rw [jFormA_add_left, jFormA_smul_left]

theorem mjFormA_eq_of_forall {u v : MJVec K ks} (h : ∀ w, mjFormA u w = mjFormA v w) :
    u = v := by
  funext α
  apply jFormA_eq_of_forall; intro x
  have h1 := h (mjEmbed α x)
  unfold mjFormA mjEmbed at h1
  have hL : finSum s (fun β => jFormA (u β) (if h : β = α then h ▸ x else jvzero)) = jFormA (u α) x := by
    have hc : finSum s (fun β => jFormA (u β) (if h : β = α then h ▸ x else jvzero)) =
        finSum s (fun β => if β = α then jFormA (u α) x else KField.zero) := by
      apply finSum_congr; intro β
      by_cases hβα : β = α
      · subst hβα; simp
      · simp only [hβα, ↓reduceDIte, ↓reduceIte]
        exact (jordanPencil K (ks β) KField.zero).A_zero_right (u β)
    rw [hc, finSum_single]
  have hR : finSum s (fun β => jFormA (v β) (if h : β = α then h ▸ x else jvzero)) = jFormA (v α) x := by
    have hc : finSum s (fun β => jFormA (v β) (if h : β = α then h ▸ x else jvzero)) =
        finSum s (fun β => if β = α then jFormA (v α) x else KField.zero) := by
      apply finSum_congr; intro β
      by_cases hβα : β = α
      · subst hβα; simp
      · simp only [hβα, ↓reduceDIte, ↓reduceIte]
        exact (jordanPencil K (ks β) KField.zero).A_zero_right (v β)
    rw [hc, finSum_single]
  rw [hL, hR] at h1; exact h1

/-- Every `φ ∈ Aut(V_J, J)` commutes with the recursion operator `P`. -/
theorem multiJordan_aut_comm_P {μ : Fin s → K} (φ : AutPencil (multiJordanPencil K μ ks))
    (u : MJVec K ks) : φ.toFun (mjP μ u) = mjP μ (φ.toFun u) := by
  apply mjFormA_eq_of_forall; intro w
  have hA := φ.preserves_A (mjP μ u) (φ.invFun w)
  have hB := φ.preserves_B u (φ.invFun w)
  rw [φ.right_inv] at hA hB
  change mjFormA (φ.toFun (mjP μ u)) w = mjFormA (mjP μ u) (φ.invFun w) at hA
  change mjFormB μ (φ.toFun u) w = mjFormB μ u (φ.invFun w) at hB
  rw [hA, mjFormA_mjP, ← hB, ← mjFormA_mjP]

/-- Shifted recursion operator `P - c I` iterated `d` times. -/
def mjPShiftIter (μ : Fin s → K) (c : K) : Nat → MJVec K ks → MJVec K ks
  | 0, u => u
  | d + 1, u => mjvadd (mjP μ (mjPShiftIter μ c d u)) (mjvsmul (⊝c) (mjPShiftIter μ c d u))

theorem multiJordan_aut_comm_PShiftIter {μ : Fin s → K} (φ : AutPencil (multiJordanPencil K μ ks))
    (c : K) (d : Nat) (u : MJVec K ks) :
    φ.toFun (mjPShiftIter μ c d u) = mjPShiftIter μ c d (φ.toFun u) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold mjPShiftIter
    change φ.toFun (KVecSpace.vadd (K := K) (mjP μ (mjPShiftIter μ c d u))
            (KVecSpace.vsmul (⊝c) (mjPShiftIter μ c d u))) = _
    rw [φ.map_add, φ.map_smul, multiJordan_aut_comm_P, ih]
    rfl

/-- For `c ≠ 0`, `c I + N` is injective on `JVec K k`! -/
theorem jShift_injective {r' : Nat} {k' : Fin r' → Nat} (c : K) (hc : c ≠ KField.zero)
    (x : JVec K k') (hx : jvadd (jvsmul c x) (jN x) = jvzero) : x = jvzero := by
  funext b sd j
  have hcoord : ∀ (m : Nat) (hm : m < k' b), x b sd ⟨m, hm⟩ = KField.zero := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := congrFun (congrFun (congrFun hx b) sd) ⟨0, hm⟩
      simp only [jvadd, jvsmul, jN, jvzero, Nat.lt_irrefl, ↓reduceDIte, kadd_zero] at h0
      cases kmul_eq_zero h0 with
      | inl h => exact absurd h hc
      | inr h => exact h
    | succ m ih =>
      intro hm
      have h0 := congrFun (congrFun (congrFun hx b) sd) ⟨m + 1, hm⟩
      simp only [jvadd, jvsmul, jN, jvzero, Nat.succ_pos, ↓reduceDIte] at h0
      have hprev : x b sd ⟨m + 1 - 1, by omega⟩ = KField.zero := ih (by omega)
      rw [hprev, kadd_zero] at h0
      cases kmul_eq_zero h0 with
      | inl h => exact absurd h hc
      | inr h => exact h
  exact hcoord j.val j.isLt

/-- Maximum block size in a single-eigenvalue Jordan space. -/
def maxBlockSize {r' : Nat} (k' : Fin r' → Nat) : Nat :=
  let rec go : (m : Nat) → m ≤ r' → Nat
    | 0, _ => 0
    | m + 1, hm => max (go m (by omega)) (k' ⟨m, hm⟩)
  go r' (Nat.le_refl r')

theorem le_maxBlockSize {r' : Nat} (k' : Fin r' → Nat) (b : Fin r') :
    k' b ≤ maxBlockSize k' := by
  unfold maxBlockSize
  have hgo : ∀ (m : Nat) (hm : m ≤ r'), b.val < m → k' b ≤ maxBlockSize.go k' m hm := by
    intro m
    induction m with
    | zero => intro _ hb; omega
    | succ m ih =>
      intro hm hb
      simp only [maxBlockSize.go]
      by_cases hbm : b.val = m
      · have heq : (⟨m, hm⟩ : Fin r') = b := Fin.ext hbm.symm
        rw [heq]; exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_max_left _ _)
  exact hgo r' (Nat.le_refl r') b.isLt

/-- **EIGENVALUE SPLITTING THEOREM**:
    For distinct eigenvalues `μ : Fin s → K`, every `φ ∈ Aut(V_J, J)` preserves each
    generalized eigenspace `V_J(μ_α)`! -/
theorem multiJordan_aut_preserves_eigenspace
    {μ : Fin s → K} (hμ : ∀ α β, μ α = μ β → α = β)
    (φ : AutPencil (multiJordanPencil K μ ks))
    (α : Fin s) (x : JVec K (ks α)) (β : Fin s) (hne : β ≠ α) :
    φ.toFun (mjEmbed α x) β = jvzero := by
  let M := maxBlockSize (ks α)
  -- (P - μ α I)^M (mjEmbed α x) = 0!
  have hkill : ∀ (d : Nat),
      mjPShiftIter μ (μ α) d (mjEmbed α x) = mjEmbed α (jNIter d x) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      unfold mjPShiftIter; rw [ih]
      funext γ b sd j
      unfold mjvadd mjvsmul mjP mjEmbed jvadd jvsmul
      by_cases hγα : γ = α
      · subst hγα
        simp only [↓reduceDIte, jNIter]
        rw [KField.add_comm (μ γ *ₖ _), KField.add_assoc,
            ← kright_distrib, kadd_right_neg, kzero_mul, kadd_zero]
      · simp only [hγα, ↓reduceDIte, jvzero, jN]
        by_cases hj : j.val > 0 <;> simp [hj, kmul_zero, kadd_zero]
  have hzeroM : mjPShiftIter μ (μ α) M (mjEmbed α x) = mjvzero := by
    rw [hkill M]
    funext γ b sd j
    unfold mjEmbed mjvzero
    by_cases hγα : γ = α
    · subst hγα
      simp only [↓reduceDIte, jNIter_eq]
      have hge : ¬ (M ≤ j.val) := by have := le_maxBlockSize (ks γ) b; have := j.isLt; omega
      simp [hge, jvzero]
    · simp [hγα]
  -- Hence (P - μ α I)^M (φ(mjEmbed α x)) = 0!
  have hφzero : mjPShiftIter μ (μ α) M (φ.toFun (mjEmbed α x)) = mjvzero := by
    have h0 : φ.toFun mjvzero = mjvzero := φ.map_zero
    rw [← multiJordan_aut_comm_PShiftIter, hzeroM, h0]
  -- On component β ≠ α, (μ β - μ α) ≠ 0, so (P - μ α I) = (μ β - μ α) I + N_β is injective!
  have hcne : μ β -ₖ μ α ≠ KField.zero := by
    intro hc
    rw [ksub_eq_zero_iff] at hc
    exact hne (hμ β α hc)
  have hinj_iter : ∀ (d : Nat) (v : MJVec K ks),
      mjPShiftIter μ (μ α) d v β = jvzero → v β = jvzero := by
    intro d
    induction d with
    | zero => intro v hv; exact hv
    | succ d ih =>
      intro v hv
      apply ih v
      apply jShift_injective (μ β -ₖ μ α) hcne
      funext b sd j
      have h1 := congrFun (congrFun (congrFun hv b) sd) j
      dsimp only [mjPShiftIter, mjvadd, mjvsmul, mjP, jvzero] at h1
      dsimp only [jvadd, jvsmul, jvzero]
      rw [kright_distrib, kneg_mul]
      calc (μ β *ₖ mjPShiftIter μ (μ α) d v β b sd j +ₖ ⊝(μ α *ₖ mjPShiftIter μ (μ α) d v β b sd j)) +ₖ
            jN (mjPShiftIter μ (μ α) d v β) b sd j
          = μ β *ₖ mjPShiftIter μ (μ α) d v β b sd j +ₖ
            (⊝(μ α *ₖ mjPShiftIter μ (μ α) d v β b sd j) +ₖ jN (mjPShiftIter μ (μ α) d v β) b sd j) :=
            KField.add_assoc _ _ _
        _ = μ β *ₖ mjPShiftIter μ (μ α) d v β b sd j +ₖ
            (jN (mjPShiftIter μ (μ α) d v β) b sd j +ₖ ⊝(μ α *ₖ mjPShiftIter μ (μ α) d v β b sd j)) := by
            rw [KField.add_comm (⊝(μ α *ₖ _))]
        _ = (μ β *ₖ mjPShiftIter μ (μ α) d v β b sd j +ₖ jN (mjPShiftIter μ (μ α) d v β) b sd j) +ₖ
            (⊝(μ α) *ₖ mjPShiftIter μ (μ α) d v β b sd j) := by
            rw [← KField.add_assoc, kneg_mul]
        _ = KField.zero := h1
  exact hinj_iter M (φ.toFun (mjEmbed α x)) (congrFun hφzero β)

/-- Helper: decomposing `u : MJVec K ks` into sum of `mjEmbed α (u α)`. -/
theorem mj_aut_splits {μ : Fin s → K} (hμ : ∀ α β, μ α = μ β → α = β)
    (φ : AutPencil (multiJordanPencil K μ ks)) (u : MJVec K ks) (α : Fin s) :
    φ.toFun u α = φ.toFun (mjEmbed α (u α)) α := by
  have hlin : ∀ (n : Nat) (f : Fin n → MJVec K ks),
      φ.toFun (fun γ b sd j => finSum n (fun i => f i γ b sd j)) =
      fun γ b sd j => finSum n (fun i => φ.toFun (f i) γ b sd j) := by
    intro n f
    induction n with
    | zero => exact φ.map_zero
    | succ n ih =>
      have hsp : (fun γ b sd j => finSum (n + 1) (fun i => f i γ b sd j)) =
          KVecSpace.vadd (K := K) (fun γ b sd j => finSum n (fun i => f i.castSucc γ b sd j)) (f (Fin.last n)) := rfl
      rw [hsp, φ.map_add, ih (fun i => f i.castSucc)]
      rfl
  have hdecomp : u = fun γ b sd j => finSum s (fun β => mjEmbed β (u β) γ b sd j) := by
    funext γ b sd j
    symm
    have hc : finSum s (fun β => mjEmbed β (u β) γ b sd j) =
        finSum s (fun β => if β = γ then u γ b sd j else KField.zero) := by
      apply finSum_congr; intro β
      unfold mjEmbed
      by_cases h : γ = β
      · subst h; simp
      · simp [h, show β ≠ γ from fun h' => h h'.symm, jvzero]
    rw [hc, finSum_single]
  have htmp : φ.toFun u α = φ.toFun (fun γ b sd j => finSum s (fun β => mjEmbed β (u β) γ b sd j)) α :=
    congrFun (congrArg φ.toFun hdecomp) α
  rw [htmp, hlin s (fun β => mjEmbed β (u β))]
  funext b sd j
  have hc : finSum s (fun β => φ.toFun (mjEmbed β (u β)) α b sd j) =
      finSum s (fun β => if β = α then φ.toFun (mjEmbed α (u α)) α b sd j else KField.zero) := by
    apply finSum_congr; intro β
    by_cases hβα : β = α
    · subst hβα; simp
    · simp only [hβα, ↓reduceIte]
      have hz := multiJordan_aut_preserves_eigenspace hμ φ β (u β) α (fun h => hβα h.symm)
      rw [hz]; rfl
  dsimp only
  rw [hc, finSum_single]

/-- Restricting `φ ∈ Aut(V_J, J)` to the `α`-th generalized eigenspace gives an element
    of `Aut(V_J(μ_α), J_α)`. -/
def mjRestrictAut {μ : Fin s → K} (hμ : ∀ α β, μ α = μ β → α = β)
    (φ : AutPencil (multiJordanPencil K μ ks)) (α : Fin s) :
    AutPencil (jordanPencil K (ks α) (μ α)) where
  toFun := fun x => φ.toFun (mjEmbed α x) α
  invFun := fun x => φ.invFun (mjEmbed α x) α
  left_inv := fun x => by
    have h1 := congrFun (φ.left_inv (mjEmbed α x)) α
    have h2 : φ.symm.toFun (φ.toFun (mjEmbed α x)) α =
        φ.symm.toFun (mjEmbed α (φ.toFun (mjEmbed α x) α)) α :=
      mj_aut_splits hμ φ.symm (φ.toFun (mjEmbed α x)) α
    change φ.symm.toFun (mjEmbed α (φ.toFun (mjEmbed α x) α)) α = x
    change φ.symm.toFun (φ.toFun (mjEmbed α x)) α = mjEmbed α x α at h1
    rw [← h2, h1]; simp [mjEmbed]
  right_inv := fun x => by
    have h1 := congrFun (φ.right_inv (mjEmbed α x)) α
    have h2 : φ.toFun (φ.invFun (mjEmbed α x)) α =
        φ.toFun (mjEmbed α (φ.invFun (mjEmbed α x) α)) α :=
      mj_aut_splits hμ φ (φ.invFun (mjEmbed α x)) α
    rw [← h2, h1]; simp [mjEmbed]
  map_add := fun x y => by
    have hadd : mjEmbed α (jvadd x y) = mjvadd (mjEmbed α x) (mjEmbed α y) := by
      funext β b sd j; unfold mjEmbed mjvadd jvadd
      by_cases hβα : β = α
      · subst hβα; simp
      · simp [hβα, jvzero, kadd_zero]
    change φ.toFun (mjEmbed α (jvadd x y)) α = _
    rw [hadd]; exact congrFun (φ.map_add (mjEmbed α x) (mjEmbed α y)) α
  map_smul := fun c x => by
    have hsm : mjEmbed α (jvsmul c x) = mjvsmul c (mjEmbed α x) := by
      funext β b sd j; unfold mjEmbed mjvsmul jvsmul
      by_cases hβα : β = α
      · subst hβα; simp
      · simp [hβα, jvzero, kmul_zero]
    change φ.toFun (mjEmbed α (jvsmul c x)) α = _
    rw [hsm]; exact congrFun (φ.map_smul c (mjEmbed α x)) α
  preserves_A := fun x y => by
    have hA := φ.preserves_A (mjEmbed α x) (mjEmbed α y)
    change mjFormA (φ.toFun (mjEmbed α x)) (φ.toFun (mjEmbed α y)) =
           mjFormA (mjEmbed α x) (mjEmbed α y) at hA
    unfold mjFormA at hA
    have hL : finSum s (fun β => jFormA (φ.toFun (mjEmbed α x) β) (φ.toFun (mjEmbed α y) β)) =
        jFormA (φ.toFun (mjEmbed α x) α) (φ.toFun (mjEmbed α y) α) := by
      have hc : finSum s (fun β => jFormA (φ.toFun (mjEmbed α x) β) (φ.toFun (mjEmbed α y) β)) =
          finSum s (fun β => if β = α then jFormA (φ.toFun (mjEmbed α x) α) (φ.toFun (mjEmbed α y) α) else KField.zero) := by
        apply finSum_congr; intro β
        by_cases hβα : β = α
        · subst hβα; simp
        · simp only [hβα, ↓reduceIte]
          rw [multiJordan_aut_preserves_eigenspace hμ φ α x β hβα]
          exact (jordanPencil K (ks β) KField.zero).A_zero_left _
      rw [hc, finSum_single]
    have hR : finSum s (fun β => jFormA (mjEmbed α x β) (mjEmbed α y β)) = jFormA x y := by
      have hc : finSum s (fun β => jFormA (mjEmbed α x β) (mjEmbed α y β)) =
          finSum s (fun β => if β = α then jFormA x y else KField.zero) := by
        apply finSum_congr; intro β
        by_cases hβα : β = α
        · subst hβα; simp [mjEmbed]
        · simp only [hβα, ↓reduceIte, mjEmbed, ↓reduceDIte]
          exact (jordanPencil K (ks β) KField.zero).A_zero_left _
      rw [hc, finSum_single]
    rw [hL, hR] at hA; exact hA
  preserves_B := fun x y => by
    have hB := φ.preserves_B (mjEmbed α x) (mjEmbed α y)
    change mjFormB μ (φ.toFun (mjEmbed α x)) (φ.toFun (mjEmbed α y)) =
           mjFormB μ (mjEmbed α x) (mjEmbed α y) at hB
    unfold mjFormB at hB
    have hL : finSum s (fun β => jFormB (μ β) (φ.toFun (mjEmbed α x) β) (φ.toFun (mjEmbed α y) β)) =
        jFormB (μ α) (φ.toFun (mjEmbed α x) α) (φ.toFun (mjEmbed α y) α) := by
      have hc : finSum s (fun β => jFormB (μ β) (φ.toFun (mjEmbed α x) β) (φ.toFun (mjEmbed α y) β)) =
          finSum s (fun β => if β = α then jFormB (μ α) (φ.toFun (mjEmbed α x) α) (φ.toFun (mjEmbed α y) α) else KField.zero) := by
        apply finSum_congr; intro β
        by_cases hβα : β = α
        · subst hβα; simp
        · simp only [hβα, ↓reduceIte]
          rw [multiJordan_aut_preserves_eigenspace hμ φ α x β hβα]
          exact (jordanPencil K (ks β) (μ β)).B_zero_left _
      rw [hc, finSum_single]
    have hR : finSum s (fun β => jFormB (μ β) (mjEmbed α x β) (mjEmbed α y β)) = jFormB (μ α) x y := by
      have hc : finSum s (fun β => jFormB (μ β) (mjEmbed α x β) (mjEmbed α y β)) =
          finSum s (fun β => if β = α then jFormB (μ α) x y else KField.zero) := by
        apply finSum_congr; intro β
        by_cases hβα : β = α
        · subst hβα; simp [mjEmbed]
        · simp only [hβα, ↓reduceIte, mjEmbed, ↓reduceDIte]
          exact (jordanPencil K (ks β) (μ β)).B_zero_left _
      rw [hc, finSum_single]
    rw [hL, hR] at hB; exact hB

/-- Product constructor: combining automorphisms `φ_α ∈ Aut(V_J(μ_α), J_α)` into `Aut(V_J, J)`. -/
def mjProdAut (μ : Fin s → K) (φs : (α : Fin s) → AutPencil (jordanPencil K (ks α) (μ α))) :
    AutPencil (multiJordanPencil K μ ks) where
  toFun := fun u α => (φs α).toFun (u α)
  invFun := fun u α => (φs α).invFun (u α)
  left_inv := fun u => by funext α; exact (φs α).left_inv (u α)
  right_inv := fun u => by funext α; exact (φs α).right_inv (u α)
  map_add := fun u v => by funext α; exact (φs α).map_add (u α) (v α)
  map_smul := fun c u => by funext α; exact (φs α).map_smul c (u α)
  preserves_A := fun u v => by
    change finSum s (fun α => jFormA ((φs α).toFun (u α)) ((φs α).toFun (v α))) =
           finSum s (fun α => jFormA (u α) (v α))
    apply finSum_congr; intro α; exact (φs α).preserves_A (u α) (v α)
  preserves_B := fun u v => by
    change finSum s (fun α => jFormB (μ α) ((φs α).toFun (u α)) ((φs α).toFun (v α))) =
           finSum s (fun α => jFormB (μ α) (u α) (v α))
    apply finSum_congr; intro α; exact (φs α).preserves_B (u α) (v α)

/-- **MAIN THEOREM (Problem 5.2, Part 1 — General Multi-Eigenvalue Pure Jordan Pencils)**:
    For ANY pure Jordan bi-Poisson space `V_J = ⨁_α V_J(μ_α)` with distinct eigenvalues `μ_α`
    and arbitrary Jordan block sizes `ks α`, two vectors `u, v ∈ V_J` lie in the same
    `Aut(V_J, J)`-orbit IF AND ONLY IF for every eigenvalue `α`, their `α`-components have
    the same height-depth invariant `SameHeightDepth (u α) (v α)`! -/
theorem jordan_multi_orbit_iff {μ : Fin s → K} (hμ : ∀ α β, μ α = μ β → α = β)
    (u v : MJVec K ks) :
    InSameOrbit (multiJordanPencil K μ ks) u v ↔
    ∀ α : Fin s, SameHeightDepth (u α) (v α) := by
  constructor
  · rintro ⟨φ, rfl⟩ α
    have heq : φ.toFun u α = (mjRestrictAut hμ φ α).toFun (u α) := mj_aut_splits hμ φ u α
    rw [heq]
    exact sameHeightDepth_of_aut (mjRestrictAut hμ φ α) (u α)
  · intro hall
    have hex : ∀ α : Fin s, ∃ φ : AutPencil (jordanPencil K (ks α) (μ α)), φ.toFun (u α) = v α :=
      fun α => (jordan_single_orbit_iff (μ α) (u α) (v α)).mpr (hall α)
    let φs : (α : Fin s) → AutPencil (jordanPencil K (ks α) (μ α)) :=
      fun α => Classical.choose (hex α)
    refine ⟨mjProdAut μ φs, ?_⟩
    funext α
    exact Classical.choose_spec (hex α)

/-- **MAIN THEOREM (Problem 5.2, Part 2 — General Multi-Eigenvalue Pure Jordan Pencils)**:
    Over any field `K` with `1 + 1 ≠ 0`, a subspace `U ⊆ V_J = ⨁_α V_J(μ_α)` is
    `Aut(V_J, J)`-invariant IF AND ONLY IF `U` splits as the direct sum across eigenspaces of
    hyperinvariant subspaces `U_α ⊆ V_J(μ_α)`! -/
theorem jordan_multi_invariant_subspace_iff
    (htwo : (KField.one : K) +ₖ KField.one ≠ KField.zero)
    {μ : Fin s → K} (hμ : ∀ α β, μ α = μ β → α = β)
    (U : MJVec K ks → Prop) :
    IsAutInvariant (multiJordanPencil K μ ks) U ↔
    IsSubspace K (MJVec K ks) U ∧
      (∀ u, U u ↔ ∀ α, U (mjEmbed α (u α))) ∧
      (∀ α, IsHyperinvariant (fun x => U (mjEmbed α x))) := by
  -- Negation automorphism on a single eigenspace α₀: (-I on α₀, +I on all β ≠ α₀)
  let negOn : Fin s → AutPencil (multiJordanPencil K μ ks) := fun α₀ =>
    mjProdAut μ (fun α =>
      if α = α₀ then
        mkJordanAut (μ α) (fun x => jvsmul (⊝(KField.one : K)) x)
          (fun x => jvsmul (⊝(KField.one : K)) x)
          (fun x => by funext b sd j; unfold jvsmul; rw [← KField.mul_assoc, kneg_mul_neg, KField.one_mul, KField.one_mul])
          (fun x => by funext b sd j; unfold jvsmul; rw [← KField.mul_assoc, kneg_mul_neg, KField.one_mul, KField.one_mul])
          (fun x y => by funext b sd j; unfold jvsmul jvadd; exact KField.left_distrib _ _ _)
          (fun c x => by funext b sd j; unfold jvsmul; rw [← KField.mul_assoc, KField.mul_comm _ c, KField.mul_assoc])
          (fun x y => by
            have hsr : jFormA x (jvsmul (⊝(KField.one : K)) y) = ⊝(KField.one : K) *ₖ jFormA x y :=
              (jordanPencil K (ks α) (μ α)).A_smul_right (⊝(KField.one : K)) x y
            rw [jFormA_smul_left, hsr, ← KField.mul_assoc, kneg_mul_neg, KField.one_mul, KField.one_mul])
          (fun x => (jN_smul _ x).symm)
      else AutPencil.id _)
  constructor
  · rintro ⟨hsub, hinv⟩
    have hsplit : ∀ u, U u ↔ ∀ α, U (mjEmbed α (u α)) := by
      intro u
      constructor
      · intro hu α₀
        have hneg : U ((negOn α₀).toFun u) := hinv (negOn α₀) u hu
        have hdiff := hsub.add_mem _ _ hu (hsub.smul_mem (⊝(KField.one : K)) _ hneg)
        have hscal := hsub.smul_mem (KField.inv ((KField.one : K) +ₖ KField.one)) _ hdiff
        have heq : mjvsmul (KField.inv ((KField.one : K) +ₖ KField.one))
            (mjvadd u (mjvsmul (⊝(KField.one : K)) ((negOn α₀).toFun u))) = mjEmbed α₀ (u α₀) := by
          funext α b sd j
          unfold mjvsmul mjvadd mjEmbed jvsmul jvadd
          dsimp only [negOn, mjProdAut]
          by_cases hα : α = α₀
          · subst hα
            simp only [↓reduceIte, ↓reduceDIte, mkJordanAut, jvsmul]
            rw [← KField.mul_assoc, kneg_mul_neg, KField.one_mul, KField.one_mul]
            calc KField.inv ((KField.one : K) +ₖ KField.one) *ₖ (u α b sd j +ₖ u α b sd j)
                = KField.inv ((KField.one : K) +ₖ KField.one) *ₖ (KField.one *ₖ u α b sd j +ₖ KField.one *ₖ u α b sd j) := by
                    rw [KField.one_mul]
              _ = KField.inv ((KField.one : K) +ₖ KField.one) *ₖ (((KField.one : K) +ₖ KField.one) *ₖ u α b sd j) := by
                    rw [← kright_distrib]
              _ = (KField.inv ((KField.one : K) +ₖ KField.one) *ₖ ((KField.one : K) +ₖ KField.one)) *ₖ u α b sd j := by
                    rw [← KField.mul_assoc]
              _ = u α b sd j := by rw [kinv_mul_cancel htwo, KField.one_mul]
          · simp only [hα, ↓reduceIte, ↓reduceDIte, AutPencil.id, jvzero]
            rw [kneg_mul, KField.one_mul, kadd_right_neg, kmul_zero]
        rw [← heq]; exact hscal
      · intro hall
        have hsum : ∀ (n : Nat) (f : Fin n → MJVec K ks),
            (∀ i, U (f i)) → U (fun α b sd j => finSum n (fun i => f i α b sd j)) := by
          intro n f hf
          induction n with
          | zero => exact hsub.zero_mem
          | succ n ih =>
            have hsp : (fun α b sd j => finSum (n + 1) (fun i => f i α b sd j)) =
                mjvadd (fun α b sd j => finSum n (fun i => f i.castSucc α b sd j)) (f (Fin.last n)) := rfl
            rw [hsp]
            exact hsub.add_mem _ _ (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))
        have hu_eq : u = fun α b sd j => finSum s (fun β => mjEmbed β (u β) α b sd j) := by
          funext α b sd j; symm
          have hc : finSum s (fun β => mjEmbed β (u β) α b sd j) =
              finSum s (fun β => if β = α then u α b sd j else KField.zero) := by
            apply finSum_congr; intro β; unfold mjEmbed
            by_cases h : α = β
            · subst h; simp
            · simp [h, show β ≠ α from fun h' => h h'.symm, jvzero]
          rw [hc, finSum_single]
        rw [hu_eq]
        exact hsum s (fun β => mjEmbed β (u β)) hall
    refine ⟨hsub, hsplit, fun α => ?_⟩
    rw [← jordan_single_invariant_subspace_iff htwo (μ α)]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · have h0 : mjEmbed (K := K) (ks := ks) α jvzero = mjvzero := by
        funext β b sd j; unfold mjEmbed mjvzero
        by_cases h : β = α
        · subst h; simp [jvzero]
        · simp [h]
      change U (mjEmbed α jvzero)
      rw [h0]; exact hsub.zero_mem
    · intro x y hx hy
      have hadd : mjEmbed (ks := ks) α (jvadd x y) = mjvadd (mjEmbed α x) (mjEmbed α y) := by
        funext β b sd j; unfold mjEmbed mjvadd jvadd
        by_cases h : β = α
        · subst h; simp
        · simp [h, jvzero, kadd_zero]
      change U (mjEmbed α (jvadd x y))
      rw [hadd]; exact hsub.add_mem _ _ hx hy
    · intro c x hx
      have hsm : mjEmbed (ks := ks) α (jvsmul c x) = mjvsmul c (mjEmbed α x) := by
        funext β b sd j; unfold mjEmbed mjvsmul jvsmul
        by_cases h : β = α
        · subst h; simp
        · simp [h, jvzero, kmul_zero]
      change U (mjEmbed α (jvsmul c x))
      rw [hsm]; exact hsub.smul_mem c _ hx
    · intro φα x hx
      let Φ : AutPencil (multiJordanPencil K μ ks) :=
        mjProdAut μ (fun β => if h : β = α then h ▸ φα else AutPencil.id _)
      have hΦ : Φ.toFun (mjEmbed α x) = mjEmbed α (φα.toFun x) := by
        funext β b sd j; dsimp only [Φ, mjProdAut]; unfold mjEmbed
        by_cases h : β = α
        · subst h; simp
        · simp [h, AutPencil.id]
      rw [← hΦ]; exact hinv Φ _ hx
  · rintro ⟨hsub, hsplit, hhyp⟩
    refine ⟨hsub, fun φ u hu => ?_⟩
    rw [hsplit] at hu ⊢
    intro α
    have hinv_α := (jordan_single_invariant_subspace_iff htwo (μ α) (fun x => U (mjEmbed α x))).mpr (hhyp α)
    have h1 := hinv_α.2 (mjRestrictAut hμ φ α) (u α) (hu α)
    have heq : (mjRestrictAut hμ φ α).toFun (u α) = φ.toFun u α := (mj_aut_splits hμ φ u α).symm
    rw [heq] at h1
    exact h1

end MultiJordan
end Jordan

/-! ## Section 5: Orbit-Count Separation / Dichotomy (Jordan vs Kronecker) -/

section Separation
variable {K : Type} [KField K]

/-- On any single Kronecker block `K(k)` with `k ≥ 2`, the family `t ↦ (p_t, 0)` where
    `p_t(0) = 1`, `p_t(1) = t` (and `0` elsewhere) embeds `K` injectively into the set
    of `Aut(K(k), J)`-orbits on the generic locus `P \ {0} × Q`! -/
theorem kronecker_generic_orbit_param {k : Nat} (hk : k ≥ 2) (t₁ t₂ : K) :
    let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    let pt : K → Kronecker.KVec K 1 k := fun t =>
      (fun _ i => if i.val = 0 then KField.one else if i.val = 1 then t else KField.zero,
       fun _ _ => KField.zero)
    InSameOrbit (Kronecker.kroneckerPencil K 1 k) (pt t₁) (pt t₂) ↔ t₁ = t₂ := by
  intro z0 pt
  have hnz : ∀ t, (pt t).1 ≠ fun _ _ => KField.zero := by
    intro t h
    have h0 := congrFun (congrFun h z0) ⟨0, by omega⟩
    dsimp [pt] at h0
    exact KField.zero_ne_one h0.symm
  rw [Kronecker.kronecker_single_orbit_iff (by omega)]
  constructor
  · rintro (⟨h0, _, _⟩ | ⟨_, _, c, hc_ne, hpeq⟩)
    · exact absurd h0 (hnz t₁)
    · have h0 := congrFun (congrFun hpeq z0) ⟨0, by omega⟩
      have h1 := congrFun (congrFun hpeq z0) ⟨1, by omega⟩
      dsimp [pt] at h0 h1
      rw [kmul_one] at h0
      rw [← h0, KField.one_mul] at h1
      exact h1.symm
  · intro heq; subst heq
    right
    refine ⟨hnz t₁, hnz t₁, KField.one, KField.zero_ne_one.symm, ?_⟩
    funext a i; exact (KField.one_mul _).symm

/-- By contrast, on any single Jordan block `J(μ, k)` (`r = 1`), EVERY vector lies in
    one of at most `k + 1` orbits: `{0}` or the orbit of `je 0 false d` for `d : Fin k`! -/
theorem jordan_single_block_finite_orbits {k : Nat} (μ : K)
    (u : Jordan.JVec K (fun _ : Fin 1 => k)) :
    Jordan.SameHeightDepth u Jordan.jvzero ∨
    ∃ d : Fin k, InSameOrbit (Jordan.jordanPencil K (fun _ : Fin 1 => k) μ) u
      (Jordan.je ⟨0, Nat.zero_lt_one⟩ false d) := by
  let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  rcases Jordan.j_staircase_reduce μ u with ⟨φ, hS⟩
  cases hS.monomial z0 with
  | inl h0 =>
    left
    have hzero : φ.toFun u = Jordan.jvzero := by
      funext b s j
      have hb : b = z0 := Fin.ext (by omega)
      subst hb
      cases s with
      | false => exact h0 j
      | true => exact hS.in_W z0 j
    have hHD := Jordan.sameHeightDepth_of_aut φ u
    rw [hzero] at hHD; exact hHD
  | inr hm =>
    rcases hm with ⟨d, hd⟩
    right
    refine ⟨d, φ, ?_⟩
    funext b s j
    have hb : b = z0 := Fin.ext (by omega)
    subst hb
    cases s with
    | false =>
      rw [hd j]
      unfold Jordan.je
      by_cases hjd : j = d
      · subst hjd; simp [z0]
      · have hne : j.val ≠ d.val := fun h => hjd (Fin.ext h)
        simp [z0, hjd, hne]
    | true =>
      rw [hS.in_W z0 j]
      unfold Jordan.je; simp

end Separation

end BiPoisson

/-! ## Foundation Footprint Audit -/
#print axioms BiPoisson.Kronecker.kronecker_single_orbit_iff
#print axioms BiPoisson.Kronecker.kronecker_multi_orbit_iff
#print axioms BiPoisson.Kronecker.kronecker_single_invariant_subspace_iff
#print axioms BiPoisson.Jordan.jordan_single_orbit_iff
#print axioms BiPoisson.Jordan.jordan_single_invariant_subspace_iff
#print axioms BiPoisson.Jordan.multiJordan_aut_preserves_eigenspace
#print axioms BiPoisson.Jordan.jordan_multi_orbit_iff
#print axioms BiPoisson.Jordan.jordan_multi_invariant_subspace_iff
#print axioms BiPoisson.kronecker_generic_orbit_param
#print axioms BiPoisson.jordan_single_block_finite_orbits


