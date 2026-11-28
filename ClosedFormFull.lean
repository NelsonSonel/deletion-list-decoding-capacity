/-
  ClosedForm.lean — pure Lean 4 (v4.33.1) core, **no Mathlib, no `sorry`, no `native_decide`**.

  Formal proof of the closed-form Kulkarni–Kiyavash dual inequality (Theorem 1 of
  `CLOSED_FORM_THEOREM.md`), over an arbitrary alphabet `α` with decidable equality:

    for every t ≥ 1 and every word x with |x| > t,
        Σ_{y ∈ D_t(x)} 1 / C(r(y)+t-1, t)  ≥  1,

  where D_t(x) is the set of length-(|x|-t) subsequences of x and r(y) the number of runs of y.

  Main results:
  * `CF.closed_form_dual` — Theorem 1, stated for ANY duplicate-free list `L` whose members are
    exactly the subsequences `y <+ x` with `|y| + t = |x|`.
  * `CF.code_bound` — Theorem 2 (weak LP duality): a t-deletion-correcting code `C` of length `n`
    satisfies `|C| ≤ Σ_{y ∈ Y} 1/C(r(y)+t-1, t)` for any duplicate-free `Y ⊇ {words of length n-t}`.
  * Building blocks:
    - `CF.canon_mem`, `CF.canon_nodup`: Lemma 1. The deletion chain's positive paths enumerate every
      subsequence exactly once. A letter equal to the current state must be kept.
    - `CF.I_Dz`, `CF.I_mono`, `CF.beta_closed`, `CF.beta_pos`: the integral ∫₀¹ as the rational
      functional I(z^k) = 1/(k+1), with ∫ p' = p(1) - p(0) and ∫ z^a(1-z)^b = a! b!/(a+b+1)! > 0.
    - `CF.H_a_succ`, `CF.H_s`, `CF.H_c_succ`, …: the four H-recurrences (Lemma 4).
    - `CF.K_eq`: the derivation identity (Lemma 3 + Leibniz), written coefficientwise in u:
      K^m_s(x) = m·g^m_s(x) + z(1-z)·(d/dz) C^{m-1}_s(x).
    - `CF.H_PosD`, `CF.K_PosZ`: positivity (Corollary 5). H and K are nonnegative integer
      combinations of the Bernstein monomials z^a (1-z)^b; `CF.main_canon` assembles the proof.

  Design:
  * Polynomials in z are coefficient functions `Int → Rat`. Only linear operations are used:
    `Z` = multiplication by z, `W` = multiplication by (1-z), `Dz` = d/dz.
  * The variable u is eliminated by indexing every object by its number of deletions m.

  Not formalized here (proved in `CLOSED_FORM_THEOREM.md` and machine-checked in `verify_proof.py`):
  * the equality case (F = 1 iff all runs have length ≥ t+1);
  * the closed-form evaluation Σ_{y ∈ [q]^{n-t}} 1/C(r(y)+t-1,t) = (q^n - qΣ_{j<t}(q-1)^j C(n-1,j)) / ((q-1)^t C(n-1,t));
  * Corollary 3.

  Check:  `lean ClosedForm.lean`  (toolchain leanprover/lean4:v4.33.1; no lake project needed).
  The `#print axioms` lines at the end report only `propext`, `Classical.choice`, `Quot.sound`.

  Proof idea (derivation D = u∂_u + u/(1-u)·z(1-z)∂_z on the chain's transfer matrices): found by a
  parallel prover agent, refereed and completed in this directory.
-/

namespace CF

/-! ## A. finite sums over `0..N-1` -/

def fsum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => fsum n f + f n

theorem fsum_congr (N : Nat) (f g : Nat → Rat) (h : ∀ k, k < N → f k = g k) :
    fsum N f = fsum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem fsum_add (N : Nat) (f g : Nat → Rat) :
    fsum N (fun k => f k + g k) = fsum N f + fsum N g := by
  induction N with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_sub (N : Nat) (f g : Nat → Rat) :
    fsum N (fun k => f k - g k) = fsum N f - fsum N g := by
  induction N with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_smul (N : Nat) (c : Rat) (f : Nat → Rat) :
    fsum N (fun k => c * f k) = c * fsum N f := by
  induction N with
  | zero => simp only [fsum]; grind
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_zero (N : Nat) : fsum N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_delta (N a : Nat) (c : Rat) (h : a < N) :
    fsum N (fun k => if k = a then c else 0) = c := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [fsum]
    by_cases han : a = n
    · subst han
      have : fsum a (fun k => if k = a then c else 0) = 0 := by
        rw [fsum_congr a _ (fun _ => 0) (fun k hk => by simp; omega)]
        exact fsum_zero a
      rw [this]; simp only [if_true]; grind
    · rw [ih (by omega)]; simp only [Ne.symm han, if_false]; grind

/-- `fsum (N+1) f = f 0 + fsum N (f ∘ succ)` -/
theorem fsum_succ_left (N : Nat) (f : Nat → Rat) :
    fsum (N+1) f = f 0 + fsum N (fun k => f (k+1)) := by
  induction N with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    rw [fsum, ih]; simp only [fsum]; grind

theorem fsum_nonneg (N : Nat) (f : Nat → Rat) (h : ∀ k, k < N → 0 ≤ f k) : 0 ≤ fsum N f := by
  induction N with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [fsum]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    grind

/-! ## B. polynomials in `z` as coefficient functions `Int → Rat` (linear operations only) -/

abbrev Poly := Int → Rat

def pzero : Poly := fun _ => 0
def padd (p q : Poly) : Poly := fun k => p k + q k
def psub (p q : Poly) : Poly := fun k => p k - q k
def psmul (c : Rat) (p : Poly) : Poly := fun k => c * p k
/-- multiplication by `z` -/
def Z (p : Poly) : Poly := fun k => p (k - 1)
/-- multiplication by `1 - z` -/
def W (p : Poly) : Poly := fun k => p k - p (k - 1)
/-- formal derivative `d/dz` -/
def Dz (p : Poly) : Poly := fun k => ((k : Rat) + 1) * p (k + 1)

/-- zero coefficients at negative indices -/
def Causal (p : Poly) : Prop := ∀ k : Int, k < 0 → p k = 0
/-- zero coefficients at indices `≥ N` -/
def Bnd (N : Nat) (p : Poly) : Prop := ∀ k : Int, (N : Int) ≤ k → p k = 0

/-- the integral `∫₀¹ p(z) dz` for polynomials of degree `< N` -/
def I (N : Nat) (p : Poly) : Rat := fsum N (fun k => p (k : Int) / ((k : Rat) + 1))
/-- value at `z = 1` -/
def E1 (N : Nat) (p : Poly) : Rat := fsum N (fun k => p (k : Int))

theorem ZW_comm (p : Poly) : Z (W p) = W (Z p) := by
  funext k; simp [Z, W]

theorem I_add (N : Nat) (p q : Poly) : I N (padd p q) = I N p + I N q := by
  unfold I padd
  rw [← fsum_add]; apply fsum_congr; intro k _; grind

theorem I_sub (N : Nat) (p q : Poly) : I N (psub p q) = I N p - I N q := by
  unfold I psub
  rw [← fsum_sub]; apply fsum_congr; intro k _; grind

theorem I_smul (N : Nat) (c : Rat) (p : Poly) : I N (psmul c p) = c * I N p := by
  unfold I psmul
  rw [← fsum_smul]; apply fsum_congr; intro k _; grind

theorem E1_add (N : Nat) (p q : Poly) : E1 N (padd p q) = E1 N p + E1 N q := by
  unfold E1 padd; rw [← fsum_add]

theorem E1_sub (N : Nat) (p q : Poly) : E1 N (psub p q) = E1 N p - E1 N q := by
  unfold E1 psub; rw [← fsum_sub]

theorem E1_smul (N : Nat) (c : Rat) (p : Poly) : E1 N (psmul c p) = c * E1 N p := by
  unfold E1 psmul; rw [← fsum_smul]

/-- integration of a derivative: `∫₀¹ p' = p(1) - p(0)` -/
theorem I_Dz (N : Nat) (p : Poly) (hb : Bnd N p) :
    I N (Dz p) = E1 N p - p 0 := by
  unfold I E1 Dz
  have h1 : fsum N (fun k => ((((k : Int) : Rat) + 1) * p ((k : Int) + 1)) / ((k : Rat) + 1))
      = fsum N (fun k => p ((k : Int) + 1)) := by
    apply fsum_congr; intro k _
    have hk : ((k : Rat) + 1) ≠ 0 := by
      have : (0 : Rat) ≤ (k : Rat) := Rat.natCast_nonneg
      grind
    have hc : (((k : Int) : Rat)) = (k : Rat) := Rat.intCast_natCast k
    rw [hc]
    grind
  rw [h1]
  have h2 := fsum_succ_left N (fun k => p (k : Int))
  have h3 : fsum (N+1) (fun k => p (k : Int)) = fsum N (fun k => p (k : Int)) + p (N : Int) := rfl
  have h4 : p (N : Int) = 0 := hb _ (by omega)
  have h8 : (fun k : Nat => p ((k + 1 : Nat) : Int)) = (fun k : Nat => p ((k : Int) + 1)) := by
    funext k; congr 1
  try simp only at h2
  rw [h8] at h2
  have h0 : p ((0 : Nat) : Int) = p 0 := rfl
  rw [h0] at h2
  grind

end CF
namespace CF

/-! ## C. factorials, Beta values, Bernstein monomials `z^a (1-z)^b` -/

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => simp only [fact]; exact Nat.mul_pos (by omega) ih

/-- `beta a b = ∫₀¹ z^a (1-z)^b dz` -/
def beta : Nat → Nat → Rat
  | a, 0 => 1 / ((a : Rat) + 1)
  | a, b+1 => beta a b - beta (a+1) b

theorem beta_base_alg (A x : Rat) (hx : 0 ≤ x) (hA : 0 < A) : 1 / (x + 1) = A * 1 / ((x + 1) * A) := by
  have h1 : (x + 1) ≠ 0 := by grind
  have h2 : A ≠ 0 := by grind
  grind

theorem beta_step_alg (A B F x y : Rat) (hF : 0 < F) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A * B / F - (x + 1) * A * B / ((x + y + 2) * F) = A * ((y + 1) * B) / ((x + y + 2) * F) := by
  have h1 : (x + y + 2) ≠ 0 := by grind
  have h2 : F ≠ 0 := by grind
  grind

theorem beta_closed (b : Nat) : ∀ a : Nat,
    beta a b = ((fact a : Nat) : Rat) * ((fact b : Nat) : Rat) / ((fact (a + b + 1) : Nat) : Rat) := by
  induction b with
  | zero =>
    intro a
    have hfa : (0 : Rat) < ((fact a : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos a)
    have e1 : ((fact (a + 0 + 1) : Nat) : Rat) = ((a : Rat) + 1) * ((fact a : Nat) : Rat) := by
      simp only [fact, Rat.natCast_mul, Rat.natCast_add]; grind
    have e0 : ((fact 0 : Nat) : Rat) = 1 := by simp [fact]
    rw [e1, e0]; simp only [beta]
    exact beta_base_alg _ _ Rat.natCast_nonneg hfa
  | succ b ih =>
    intro a
    simp only [beta]
    rw [ih a, ih (a+1)]
    clear ih
    have e1 : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    have e2 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    rw [e1, e2]
    have f1 : ((fact (a + b + 1 + 1) : Nat) : Rat) = ((a : Rat) + b + 2) * ((fact (a + b + 1) : Nat) : Rat) := by
      simp only [fact, Rat.natCast_mul, Rat.natCast_add]; grind
    have f2 : ((fact (a + 1) : Nat) : Rat) = ((a : Rat) + 1) * ((fact a : Nat) : Rat) := by
      simp only [fact, Rat.natCast_mul, Rat.natCast_add]; grind
    have f3 : ((fact (b + 1) : Nat) : Rat) = ((b : Rat) + 1) * ((fact b : Nat) : Rat) := by
      simp only [fact, Rat.natCast_mul, Rat.natCast_add]; grind
    rw [f1, f2, f3]
    have hF : (0 : Rat) < ((fact (a + b + 1) : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
    exact beta_step_alg _ _ _ _ _ hF Rat.natCast_nonneg Rat.natCast_nonneg

theorem beta_pos (a b : Nat) : 0 < beta a b := by
  rw [beta_closed b a]
  have hF : (0 : Rat) < ((fact (a + b + 1) : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
  have hA : (0 : Rat) < ((fact a : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
  have hB : (0 : Rat) < ((fact b : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
  rw [Rat.lt_div_iff hF]
  have := Rat.mul_pos hA hB
  grind

/-- `mono a b` = coefficients of `z^a (1-z)^b` -/
def mono (a : Nat) : Nat → Poly
  | 0 => fun k => if k = (a : Int) then 1 else 0
  | b+1 => W (mono a b)

theorem mono_causal (a b : Nat) : Causal (mono a b) := by
  induction b with
  | zero => intro k hk; simp only [mono]; rw [if_neg (by omega)]
  | succ b ih => intro k hk; simp only [mono, W]; rw [ih k hk, ih (k-1) (by omega)]; grind

theorem mono_supp (a b : Nat) : ∀ k : Int, ((a + b : Nat) : Int) < k → mono a b k = 0 := by
  induction b with
  | zero => intro k hk; simp only [mono]; rw [if_neg (by omega)]
  | succ b ih =>
    intro k hk; simp only [mono, W]
    rw [ih k (by omega), ih (k-1) (by omega)]; grind

theorem Z_mono (a b : Nat) : Z (mono a b) = mono (a+1) b := by
  induction b with
  | zero =>
    funext k; simp only [Z, mono]
    by_cases h : k = ((a + 1 : Nat) : Int)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | succ b ih => simp only [mono]; rw [ZW_comm, ih]

theorem I_delta (N a : Nat) (h : a < N) : I N (mono a 0) = 1 / ((a : Rat) + 1) := by
  unfold I
  rw [fsum_congr N _ (fun k => if k = a then 1 / ((a : Rat) + 1) else 0)]
  · exact fsum_delta N a _ h
  · intro k _
    simp only [mono]
    by_cases hk : k = a
    · subst hk; simp
    · have : ¬ ((k : Int) = (a : Int)) := by omega
      rw [if_neg this, if_neg hk]; grind

theorem W_eq_sub (p : Poly) : W p = psub p (Z p) := by funext k; simp [W, psub, Z]

theorem I_mono (b : Nat) : ∀ (N a : Nat), a + b < N → I N (mono a b) = beta a b := by
  induction b with
  | zero => intro N a h; rw [I_delta N a (by omega)]; simp [beta]
  | succ b ih =>
    intro N a h
    simp only [mono, beta]
    rw [W_eq_sub, I_sub, Z_mono, ih N a (by omega), ih N (a+1) (by omega)]

theorem E1_delta (N a : Nat) (h : a < N) : E1 N (mono a 0) = 1 := by
  unfold E1
  rw [fsum_congr N _ (fun k => if k = a then 1 else 0)]
  · exact fsum_delta N a _ h
  · intro k _
    simp only [mono]
    by_cases hk : k = a
    · subst hk; simp
    · have : ¬ ((k : Int) = (a : Int)) := by omega
      rw [if_neg this, if_neg hk]

theorem E1_mono (b : Nat) : ∀ (N a : Nat), a + b < N → E1 N (mono a b) = if b = 0 then 1 else 0 := by
  induction b with
  | zero => intro N a h; rw [E1_delta N a (by omega)]; simp
  | succ b ih =>
    intro N a h
    simp only [mono]
    rw [W_eq_sub, E1_sub, Z_mono, ih N a (by omega), ih N (a+1) (by omega)]
    simp only [Nat.add_one_ne_zero, if_false]; grind

theorem mono_at_zero (a b : Nat) : mono a b 0 = if a = 0 then 1 else 0 := by
  induction b with
  | zero =>
    simp only [mono]
    by_cases h : a = 0
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  | succ b ih =>
    simp only [mono, W]
    rw [ih, mono_causal a b (0 - 1) (by omega)]; grind

/-! ## D. nonnegative Bernstein combinations -/

def BSum : List (Nat × Nat) → Poly
  | [] => pzero
  | ab :: L => padd (mono ab.1 ab.2) (BSum L)

def DegOK (N : Nat) (L : List (Nat × Nat)) : Prop := ∀ ab, ab ∈ L → ab.1 + ab.2 < N

theorem BSum_append (L L' : List (Nat × Nat)) : BSum (L ++ L') = padd (BSum L) (BSum L') := by
  induction L with
  | nil => funext k; simp [BSum, padd, pzero]; grind
  | cons ab L ih => funext k; simp only [List.cons_append, BSum, padd, ih]; grind

theorem BSum_mapZ (L : List (Nat × Nat)) :
    BSum (L.map (fun ab => (ab.1 + 1, ab.2))) = Z (BSum L) := by
  induction L with
  | nil => funext k; simp [BSum, Z, pzero]
  | cons ab L ih =>
    simp only [List.map, BSum]; rw [ih, ← Z_mono]; funext k; simp [padd, Z]

theorem BSum_mapW (L : List (Nat × Nat)) :
    BSum (L.map (fun ab => (ab.1, ab.2 + 1))) = W (BSum L) := by
  induction L with
  | nil => funext k; simp [BSum, W, pzero]; grind
  | cons ab L ih =>
    simp only [List.map, BSum]; rw [ih]; funext k; simp only [padd, W, mono]; grind

theorem BSum_causal (L : List (Nat × Nat)) : Causal (BSum L) := by
  induction L with
  | nil => intro k _; rfl
  | cons ab L ih => intro k hk; simp only [BSum, padd]; rw [mono_causal _ _ k hk, ih k hk]; grind

theorem BSum_bnd (N : Nat) (L : List (Nat × Nat)) (h : DegOK N L) : Bnd N (BSum L) := by
  induction L with
  | nil => intro k _; rfl
  | cons ab L ih =>
    intro k hk; simp only [BSum, padd]
    have h1 := h ab (by simp)
    rw [mono_supp ab.1 ab.2 k (by omega), ih (fun c hc => h c (by simp [hc])) k hk]; grind

theorem I_BSum (N : Nat) (L : List (Nat × Nat)) (h : DegOK N L) :
    I N (BSum L) = (L.map (fun ab => beta ab.1 ab.2)).sum := by
  induction L with
  | nil => simp only [BSum, List.map, List.sum_nil]; unfold I pzero; rw [fsum_congr N _ (fun _ => 0) (fun k _ => by grind)]; exact fsum_zero N
  | cons ab L ih =>
    simp only [BSum, List.map, List.sum_cons]
    rw [I_add, I_mono ab.2 N ab.1 (h ab (by simp)), ih (fun c hc => h c (by simp [hc]))]

theorem sum_beta_nonneg (L : List (Nat × Nat)) : 0 ≤ (L.map (fun ab => beta ab.1 ab.2)).sum := by
  induction L with
  | nil => simp
  | cons ab L ih => simp only [List.map, List.sum_cons]; have := beta_pos ab.1 ab.2; grind

/-- value at `z = 1` counts the monomials with `b = 0` -/
theorem E1_BSum_pos (N : Nat) (L : List (Nat × Nat)) (h : DegOK N L) :
    ∀ ab, ab ∈ L → ab.2 = 0 → 1 ≤ E1 N (BSum L) := by
  induction L with
  | nil => intro ab hab; simp at hab
  | cons c L ih =>
    have hL : DegOK N L := fun d hd => h d (by simp [hd])
    have hnn : ∀ L' : List (Nat × Nat), DegOK N L' → 0 ≤ E1 N (BSum L') := by
      intro L' hL'
      induction L' with
      | nil => unfold E1; simp only [BSum, pzero]; rw [fsum_zero]; exact Rat.le_refl
      | cons d L' ih' =>
        simp only [BSum]; rw [E1_add, E1_mono d.2 N d.1 (hL' d (by simp))]
        have := ih' (fun e he => hL' e (by simp [he]))
        split <;> grind
    intro ab hab hb
    simp only [BSum]; rw [E1_add, E1_mono c.2 N c.1 (h c (by simp))]
    rcases List.mem_cons.mp hab with h1 | h1
    · subst h1; rw [if_pos hb]; have := hnn L hL; grind
    · have := ih hL ab h1 hb; split <;> grind

/-- value at `z = 0` counts the monomials with `a = 0` -/
theorem BSum_at_zero_pos (L : List (Nat × Nat)) : ∀ ab, ab ∈ L → ab.1 = 0 → 1 ≤ BSum L 0 := by
  have hnn : ∀ L' : List (Nat × Nat), 0 ≤ BSum L' 0 := by
    intro L'
    induction L' with
    | nil => exact Rat.le_refl
    | cons d L' ih' => simp only [BSum, padd]; rw [mono_at_zero]; split <;> grind
  induction L with
  | nil => intro ab hab; simp at hab
  | cons c L ih =>
    intro ab hab ha
    simp only [BSum, padd]; rw [mono_at_zero]
    rcases List.mem_cons.mp hab with h1 | h1
    · subst h1; rw [if_pos ha]; have := hnn L; grind
    · have := ih ab h1 ha; split <;> grind

end CF
namespace CF

/-! ## E. words, runs, and the canonical enumeration of subsequences -/

section Words
variable {α : Type} [DecidableEq α]

/-- number of runs of `y`, where the first letter counts as a new run unless it equals `s` -/
def runsFrom : Option α → List α → Nat
  | _, [] => 0
  | s, a :: l => (if s = some a then 0 else 1) + runsFrom (some a) l

/-- number of runs of a word -/
def runs (y : List α) : Nat := runsFrom none y

/-- Outputs of the positive-probability paths of the deletion chain started in state `s`:
reading `a`, the chain must keep `a` if `a` equals the state, otherwise it may keep or delete it. -/
def canon : Option α → List α → List (List α)
  | _, [] => [[]]
  | s, a :: x => (canon (some a) x).map (a :: ·) ++ (if s = some a then [] else canon s x)

theorem canon_sub : ∀ (x : List α) (s : Option α) (y : List α), y ∈ canon s x → y.Sublist x := by
  intro x
  induction x with
  | nil => intro s y h; simp [canon] at h; subst h; exact List.Sublist.slnil
  | cons a x ih =>
    intro s y h
    simp only [canon, List.mem_append, List.mem_map] at h
    rcases h with ⟨y', hy', rfl⟩ | h
    · exact (ih _ _ hy').cons_cons a
    · split at h
      · simp at h
      · exact (ih _ _ h).cons a

/-- Characterisation of the canonical outputs (any alphabet). -/
theorem canon_mem : ∀ (x : List α) (s : Option α) (y : List α),
    y ∈ canon s x ↔ (y.Sublist x ∧ ∀ c, s = some c → ¬ (c :: y).Sublist x) := by
  intro x
  induction x with
  | nil =>
    intro s y
    simp only [canon, List.mem_singleton, List.sublist_nil]
    constructor
    · intro h; subst h; refine ⟨rfl, fun c _ hc => ?_⟩; simp at hc
    · intro h; exact h.1
  | cons a x ih =>
    intro s y
    simp only [canon, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with ⟨y', hy', rfl⟩ | h
      · have h1 := (ih (some a) y').mp hy'
        have hna : ¬ (a :: y').Sublist x := h1.2 a rfl
        refine ⟨h1.1.cons_cons a, fun c _ hc => ?_⟩
        rcases List.sublist_cons_iff.mp hc with hc | ⟨r, hr, hr2⟩
        · exact hna (List.sublist_of_cons_sublist hc)
        · injection hr with _ hr; subst hr; exact hna hr2
      · split at h
        · simp at h
        · rename_i hs
          have h1 := (ih s y).mp h
          refine ⟨h1.1.cons a, fun c hc hcy => ?_⟩
          rcases List.sublist_cons_iff.mp hcy with hcy | ⟨r, hr, _⟩
          · exact h1.2 c hc hcy
          · injection hr with hca _; subst hca; exact hs hc
    · intro ⟨hsub, hns⟩
      rcases List.sublist_cons_iff.mp hsub with hx | ⟨r, rfl, hr⟩
      · -- y is already a subsequence of the tail
        by_cases hs : s = some a
        · subst hs
          exact absurd (hx.cons_cons a) (hns a rfl)
        · right
          rw [if_neg hs]
          refine (ih s y).mpr ⟨hx, fun c hc hcy => hns c hc (hcy.cons a)⟩
      · -- y = a :: r
        by_cases har : (a :: r).Sublist x
        · -- then y is a subsequence of the tail: second part (s ≠ some a)
          by_cases hs : s = some a
          · subst hs; exact absurd (har.cons_cons a) (hns a rfl)
          · right; rw [if_neg hs]
            exact (ih s (a :: r)).mpr ⟨har, fun c hc hcy => hns c hc (hcy.cons a)⟩
        · left
          exact ⟨r, (ih (some a) r).mpr ⟨hr, fun c hc hcr => by
            injection hc with hc; subst hc; exact har hcr⟩, rfl⟩

theorem canon_none_mem (x y : List α) : y ∈ canon none x ↔ y.Sublist x := by
  rw [canon_mem]; constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun c hc => by cases hc⟩

theorem canon_nodup : ∀ (x : List α) (s : Option α), (canon s x).Nodup := by
  intro x
  induction x with
  | nil => intro s; simp [canon]
  | cons a x ih =>
    intro s
    simp only [canon]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun u v huv h => huv (List.cons.inj h).2) (ih (some a))
    · split
      · exact List.nodup_nil
      · exact ih s
    · intro u hu v hv huv
      simp only [List.mem_map] at hu
      obtain ⟨u', hu', rfl⟩ := hu
      split at hv
      · simp at hv
      · have h1 := ((canon_mem x (some a) u').mp hu').2 a rfl
        have h2 := canon_sub x s v hv
        rw [← huv] at h2
        exact h1 h2

theorem canon_length (x : List α) (s : Option α) (y : List α) (h : y ∈ canon s x) :
    y.length ≤ x.length := (canon_sub x s y h).length_le

/-! ### the weighted lists and the chain generating polynomials `g` -/

/-- Bernstein exponents `(m, runs)` of the canonical outputs with exactly `m` deletions -/
def WL (s : Option α) (m : Nat) (x : List α) : List (Nat × Nat) :=
  ((canon s x).filter (fun y => y.length + m == x.length)).map (fun y => (m, runsFrom s y))

theorem WL_nil (s : Option α) (m : Nat) : WL s m [] = if m = 0 then [(0, 0)] else [] := by
  simp only [WL, canon]
  by_cases hm : m = 0
  · subst hm; simp [runsFrom]
  · rw [if_neg hm]; simp; omega

theorem WL_same (a : α) (m : Nat) (x : List α) : WL (some a) m (a :: x) = WL (some a) m x := by
  have hc : canon (some a) (a :: x) = (canon (some a) x).map (a :: ·) := by
    simp only [canon]; simp
  simp only [WL]; rw [hc, List.filter_map, List.map_map]
  congr 1
  · funext y; simp [runsFrom]
  · congr 1; funext y; simp only [Function.comp, List.length_cons]
    apply Bool.eq_iff_iff.mpr; simp; omega

theorem WL_diff (s : Option α) (a : α) (m : Nat) (x : List α) (hs : s ≠ some a) :
    WL s m (a :: x) = (WL (some a) m x).map (fun ab => (ab.1, ab.2 + 1)) ++
      (match m with
       | 0 => []
       | m' + 1 => (WL s m' x).map (fun ab => (ab.1 + 1, ab.2))) := by
  simp only [WL, canon, if_neg hs, List.filter_append, List.map_append, List.filter_map, List.map_map]
  congr 1
  · congr 1
    · funext y; simp [runsFrom, hs, Nat.add_comm]
    · congr 1; funext y; simp only [Function.comp, List.length_cons]
      apply Bool.eq_iff_iff.mpr; simp; omega
  · cases m with
    | zero =>
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.length_cons]
      intro y hy
      have := canon_length x s y hy
      simp; omega
    | succ m' =>
      congr 1
      · congr 1; funext y; simp only [List.length_cons]
        apply Bool.eq_iff_iff.mpr; simp; omega

/-- chain generating polynomial: `[u^m] g_s(x)` as a polynomial in `z` -/
def g (s : Option α) (m : Nat) (x : List α) : Poly := BSum (WL s m x)

theorem g_nil_zero (s : Option α) : g s 0 ([] : List α) = mono 0 0 := by
  funext k; simp [g, WL_nil, BSum, padd, pzero]; grind

theorem g_nil_succ (s : Option α) (m : Nat) : g s (m+1) ([] : List α) = pzero := by
  simp [g, WL_nil, BSum]

theorem g_same (a : α) (m : Nat) (x : List α) : g (some a) m (a :: x) = g (some a) m x := by
  simp [g, WL_same]

theorem g_diff_zero (s : Option α) (a : α) (x : List α) (hs : s ≠ some a) :
    g s 0 (a :: x) = W (g (some a) 0 x) := by
  simp only [g]; rw [WL_diff s a 0 x hs]; simp only [List.append_nil]; rw [BSum_mapW]

theorem g_diff_succ (s : Option α) (a : α) (m : Nat) (x : List α) (hs : s ≠ some a) :
    g s (m+1) (a :: x) = padd (W (g (some a) (m+1) x)) (Z (g s m x)) := by
  simp only [g]; rw [WL_diff s a (m+1) x hs]; simp only; rw [BSum_append, BSum_mapW, BSum_mapZ]

end Words

end CF
namespace CF

/-! ## F. cumulative polynomials, the H-polynomials, and the derivation identity -/

section Algebra
variable {α : Type} [DecidableEq α]

theorem W_padd (p q : Poly) : W (padd p q) = padd (W p) (W q) := by
  funext k; simp only [W, padd]; grind
theorem Z_padd (p q : Poly) : Z (padd p q) = padd (Z p) (Z q) := by
  funext k; simp only [Z, padd]
theorem W_pzero : W pzero = pzero := by funext k; simp only [W, pzero]; grind
theorem Z_pzero : Z pzero = pzero := by funext k; simp only [Z, pzero]

/-- cumulative `C^m_s(x) = Σ_{j ≤ m} g^j_s(x)` -/
def Cc (s : Option α) : Nat → List α → Poly
  | 0, x => g s 0 x
  | m+1, x => padd (Cc s m x) (g s (m+1) x)

/-- `Cm s m x = C^{m-1}_s(x)` with `C^{-1} = 0` -/
def Cm (s : Option α) : Nat → List α → Poly
  | 0, _ => pzero
  | m+1, x => Cc s m x

theorem Cm_succ (s : Option α) (m : Nat) (x : List α) : Cm s (m+1) x = Cc s m x := rfl

theorem Cc_eq (s : Option α) (m : Nat) (x : List α) : Cc s m x = padd (Cm s m x) (g s m x) := by
  cases m with
  | zero => funext k; simp only [Cc, Cm, padd, pzero]; grind
  | succ m => rfl

theorem Cc_nil (s : Option α) (m : Nat) : Cc s m ([] : List α) = mono 0 0 := by
  induction m with
  | zero => exact g_nil_zero s
  | succ m ih => funext k; simp only [Cc, padd]; rw [ih, g_nil_succ]; simp only [pzero]; grind

theorem Cm_nil (s : Option α) (m : Nat) : Cm s (m+1) ([] : List α) = mono 0 0 := Cc_nil s m

theorem Cc_same (a : α) (m : Nat) (x : List α) : Cc (some a) m (a :: x) = Cc (some a) m x := by
  induction m with
  | zero => simp only [Cc]; exact g_same a 0 x
  | succ m ih => simp only [Cc]; rw [ih, g_same]

theorem Cm_same (a : α) (m : Nat) (x : List α) : Cm (some a) m (a :: x) = Cm (some a) m x := by
  cases m with
  | zero => rfl
  | succ m => exact Cc_same a m x

/-- `C^m_s(a x) = (1-z) C^m_a(x) + z C^{m-1}_s(x)` for `s ≠ a` -/
theorem Cc_diff (s : Option α) (a : α) (x : List α) (hs : s ≠ some a) :
    ∀ m, Cc s m (a :: x) = padd (W (Cc (some a) m x)) (Z (Cm s m x)) := by
  intro m
  induction m with
  | zero =>
    simp only [Cc, Cm]; rw [g_diff_zero s a x hs, Z_pzero]; funext k; simp only [padd, pzero]; grind
  | succ m ih =>
    simp only [Cc, Cm]; rw [ih, g_diff_succ s a m x hs, Cc_eq s m x]
    funext k; simp only [padd, W, Z]; grind

theorem Cm_diff_succ (s : Option α) (a : α) (x : List α) (hs : s ≠ some a) (m : Nat) :
    Cm s (m+1) (a :: x) = padd (W (Cc (some a) m x)) (Z (Cm s m x)) := Cc_diff s a x hs m

/-- `[u^m] H_{s,a}(x) = (1-z)(C^m_s - C^m_a) + z g^m_s` -/
def H (s : Option α) (a : α) (m : Nat) (x : List α) : Poly :=
  padd (W (psub (Cc s m x) (Cc (some a) m x))) (Z (g s m x))

/-! ### the four recurrences -/

theorem H_nil_zero (s : Option α) (a : α) : H s a 0 ([] : List α) = Z (mono 0 0) := by
  funext k; simp only [H, Cc, g_nil_zero, padd, W, psub, Z]; grind

theorem H_nil_succ (s : Option α) (a : α) (m : Nat) : H s a (m+1) ([] : List α) = pzero := by
  funext k; simp only [H]; rw [Cc_nil, Cc_nil, g_nil_succ]; simp only [padd, W, psub, Z, pzero]; grind

theorem H_a_zero (s : Option α) (a : α) (w : List α) (hs : s ≠ some a) :
    H s a 0 (a :: w) = pzero := by
  simp only [H]
  rw [Cc_diff s a w hs 0, Cc_same, g_diff_zero s a w hs]
  simp only [Cm, Cc]
  funext k; simp only [padd, W, psub, Z, pzero]; grind

theorem H_a_succ (s : Option α) (a : α) (m : Nat) (w : List α) (hs : s ≠ some a) :
    H s a (m+1) (a :: w) = Z (H s a m w) := by
  simp only [H]
  rw [Cc_diff s a w hs (m+1), Cc_same, g_diff_succ s a m w hs]
  simp only [Cm]
  rw [Cc_eq (some a) (m+1) w]
  simp only [Cm]
  funext k; simp only [padd, W, psub, Z]; grind

theorem H_s (c a : α) (m : Nat) (w : List α) (hca : c ≠ a) :
    H (some c) a m (c :: w) =
      padd (Z (H (some c) a m w)) (Z (W (padd (g (some a) m w) (g (some c) m w)))) := by
  have hac : (some a : Option α) ≠ some c := by intro h; injection h with h; exact hca h.symm
  simp only [H]
  rw [Cc_same, Cc_diff (some a) c w hac m, g_same]
  cases m with
  | zero =>
    simp only [Cm, Cc]
    funext k; simp only [padd, W, psub, Z, pzero]; grind
  | succ m =>
    simp only [Cm]
    rw [Cc_eq (some c) (m+1) w, Cc_eq (some a) (m+1) w]
    simp only [Cm]
    funext k; simp only [padd, W, psub, Z]; grind

theorem H_c_zero (s : Option α) (a c : α) (w : List α) (hca : c ≠ a) (hsc : s ≠ some c)
    (_hsa : s ≠ some a) :
    H s a 0 (c :: w) = Z (W (g (some c) 0 w)) := by
  have hac : (some a : Option α) ≠ some c := by intro h; injection h with h; exact hca h.symm
  simp only [H]
  rw [Cc_diff s c w hsc 0, Cc_diff (some a) c w hac 0, g_diff_zero s c w hsc]
  simp only [Cm, Cc]
  funext k; simp only [padd, W, psub, Z, pzero]; grind

theorem H_c_succ (s : Option α) (a c : α) (m : Nat) (w : List α) (hca : c ≠ a)
    (hsc : s ≠ some c) (_hsa : s ≠ some a) :
    H s a (m+1) (c :: w) = padd (Z (H s a m w)) (Z (W (g (some c) (m+1) w))) := by
  have hac : (some a : Option α) ≠ some c := by intro h; injection h with h; exact hca h.symm
  simp only [H]
  rw [Cc_diff s c w hsc (m+1), Cc_diff (some a) c w hac (m+1), g_diff_succ s c m w hsc]
  simp only [Cm]
  rw [Cc_eq (some c) (m+1) w]
  simp only [Cm]
  funext k; simp only [padd, W, psub, Z]; grind

/-! ### the polynomial `K = [u^m] D g_s(x)` built by the Leibniz recursion -/

def K : Option α → Nat → List α → Poly
  | _, _, [] => pzero
  | s, m, a :: x =>
    if s = some a then K (some a) m x else
      match m with
      | 0 => W (K (some a) 0 x)
      | m' + 1 => padd (padd (Z (H s a m' x)) (W (K (some a) (m'+1) x))) (Z (K s m' x))

theorem K_same (a : α) (m : Nat) (x : List α) : K (some a) m (a :: x) = K (some a) m x := by
  cases m <;> simp [K]

theorem Dz_W (p : Poly) : Dz (W p) = psub (W (Dz p)) p := by
  funext k; simp only [Dz, W, psub, Int.sub_add_cancel, Rat.intCast_sub]; grind

theorem Dz_Z (p : Poly) : Dz (Z p) = padd (Z (Dz p)) p := by
  funext k; simp only [Dz, Z, padd, Int.sub_add_cancel, Int.add_sub_cancel, Rat.intCast_sub]
  grind

theorem Dz_pzero : Dz pzero = pzero := by funext k; simp only [Dz, pzero]; grind

theorem Dz_padd (p q : Poly) : Dz (padd p q) = padd (Dz p) (Dz q) := by
  funext k; simp only [Dz, padd]; grind

theorem Dz_mono00 : Dz (mono 0 0) = pzero := by
  funext k; simp only [Dz, mono, pzero]
  by_cases h : k + 1 = ((0 : Nat) : Int)
  · rw [if_pos h]; have : k = -1 := by omega
    subst this; simp only [Rat.intCast_neg, Rat.intCast_one]; grind
  · rw [if_neg h]; grind

/-- The derivation identity: `K^m_s(x) = m g^m_s(x) + z(1-z) d/dz C^{m-1}_s(x)`. -/
theorem K_eq : ∀ (x : List α) (s : Option α) (m : Nat),
    K s m x = padd (psmul (m : Rat) (g s m x)) (Z (W (Dz (Cm s m x)))) := by
  intro x
  induction x with
  | nil =>
    intro s m
    cases m with
    | zero => funext k; simp only [K, Cm, Dz_pzero, W_pzero, Z_pzero, padd, psmul, pzero]; grind
    | succ m =>
      funext k; simp only [K]; rw [Cm_nil, Dz_mono00, W_pzero, Z_pzero, g_nil_succ]
      simp only [padd, psmul, pzero]; grind
  | cons a x ih =>
    intro s m
    by_cases hs : s = some a
    · subst hs
      rw [K_same, ih (some a) m, g_same, Cm_same]
    · cases m with
      | zero =>
        simp only [K, if_neg hs]
        rw [ih (some a) 0, g_diff_zero s a x hs]
        simp only [Cm, Dz_pzero, W_pzero, Z_pzero]
        funext k; simp only [padd, psmul, W, pzero]; grind
      | succ m =>
        simp only [K, if_neg hs]
        rw [ih (some a) (m+1), ih s m, g_diff_succ s a m x hs, Cm_diff_succ s a x hs m]
        simp only [H, Cm_succ]
        rw [Cc_eq s m x, Dz_padd, Dz_W, Dz_Z]
        funext k
        simp only [padd, psub, psmul, W, Z, Rat.natCast_add]
        grind

end Algebra

end CF
namespace CF

/-! ## G. positivity certificates with degree bounds -/

def PosD (N : Nat) (p : Poly) : Prop := ∃ L, DegOK N L ∧ p = BSum L

theorem PosD_mono {N N' : Nat} {p : Poly} (h : N ≤ N') (hp : PosD N p) : PosD N' p := by
  obtain ⟨L, hL, rfl⟩ := hp
  exact ⟨L, fun ab hab => by have := hL ab hab; omega, rfl⟩

theorem PosD_add {N : Nat} {p q : Poly} (hp : PosD N p) (hq : PosD N q) : PosD N (padd p q) := by
  obtain ⟨L, hL, rfl⟩ := hp
  obtain ⟨L', hL', rfl⟩ := hq
  refine ⟨L ++ L', fun ab hab => ?_, (BSum_append L L').symm⟩
  rcases List.mem_append.mp hab with h | h
  · exact hL ab h
  · exact hL' ab h

theorem PosD_Z {N : Nat} {p : Poly} (hp : PosD N p) : PosD (N+1) (Z p) := by
  obtain ⟨L, hL, rfl⟩ := hp
  refine ⟨L.map (fun ab => (ab.1 + 1, ab.2)), fun ab hab => ?_, (BSum_mapZ L).symm⟩
  simp only [List.mem_map] at hab
  obtain ⟨c, hc, rfl⟩ := hab
  have := hL c hc; simp only; omega

theorem PosD_W {N : Nat} {p : Poly} (hp : PosD N p) : PosD (N+1) (W p) := by
  obtain ⟨L, hL, rfl⟩ := hp
  refine ⟨L.map (fun ab => (ab.1, ab.2 + 1)), fun ab hab => ?_, (BSum_mapW L).symm⟩
  simp only [List.mem_map] at hab
  obtain ⟨c, hc, rfl⟩ := hab
  have := hL c hc; simp only; omega

theorem PosD_zero (N : Nat) : PosD N pzero := ⟨[], fun ab hab => by simp at hab, rfl⟩

section PosWords
variable {α : Type} [DecidableEq α]

theorem runsFrom_le : ∀ (y : List α) (s : Option α), runsFrom s y ≤ y.length := by
  intro y; induction y with
  | nil => intro s; simp [runsFrom]
  | cons a y ih => intro s; simp only [runsFrom, List.length_cons]; have := ih (some a); split <;> omega

theorem runsFrom_none_pos (y : List α) (h : y ≠ []) : 1 ≤ runsFrom none y := by
  cases y with
  | nil => exact absurd rfl h
  | cons a y => simp [runsFrom]

theorem WL_deg (s : Option α) (m : Nat) (x : List α) : DegOK (x.length + 1) (WL s m x) := by
  intro ab hab
  simp only [WL, List.mem_map, List.mem_filter] at hab
  obtain ⟨y, ⟨_, hy⟩, rfl⟩ := hab
  have := runsFrom_le y s
  simp at hy; simp only; omega

theorem g_PosD (s : Option α) (m : Nat) (x : List α) : PosD (x.length + 1) (g s m x) :=
  ⟨WL s m x, WL_deg s m x, rfl⟩

theorem H_PosD : ∀ (x : List α) (s : Option α) (a : α) (m : Nat), s ≠ some a →
    PosD (x.length + 2) (H s a m x) := by
  intro x
  induction x with
  | nil =>
    intro s a m _
    cases m with
    | zero =>
      rw [H_nil_zero]
      exact PosD_Z ⟨[(0, 0)], fun ab hab => by simp at hab; subst hab; simp, by funext k; simp [BSum, padd, pzero]; grind⟩
    | succ m => rw [H_nil_succ]; exact PosD_zero _
  | cons c w ih =>
    intro s a m hsa
    simp only [List.length_cons]
    by_cases hca : c = a
    · subst hca
      cases m with
      | zero => rw [H_a_zero s c w hsa]; exact PosD_zero _
      | succ m => rw [H_a_succ s c m w hsa]; exact PosD_Z (ih s c m hsa)
    · by_cases hsc : s = some c
      · subst hsc
        rw [H_s c a m w hca]
        refine PosD_add (PosD_Z (ih (some c) a m hsa)) (PosD_Z (PosD_W ?_))
        exact PosD_mono (by omega) (PosD_add (g_PosD (some a) m w) (g_PosD (some c) m w))
      · cases m with
        | zero =>
          rw [H_c_zero s a c w hca hsc hsa]
          exact PosD_mono (by omega) (PosD_Z (PosD_W (g_PosD (some c) 0 w)))
        | succ m =>
          rw [H_c_succ s a c m w hca hsc hsa]
          refine PosD_add (PosD_Z (ih s a m hsa)) ?_
          exact PosD_mono (by omega) (PosD_Z (PosD_W (g_PosD (some c) (m+1) w)))

/-- `K` is `z` times a nonnegative Bernstein combination -/
theorem K_PosZ : ∀ (x : List α) (s : Option α) (m : Nat),
    ∃ q, PosD (x.length + 2) q ∧ K s m x = Z q := by
  intro x
  induction x with
  | nil => intro s m; exact ⟨pzero, PosD_zero _, by funext k; simp [K, Z, pzero]⟩
  | cons a x ih =>
    intro s m
    by_cases hs : s = some a
    · subst hs
      obtain ⟨q, hq, he⟩ := ih (some a) m
      exact ⟨q, PosD_mono (by simp) hq, by rw [K_same, he]⟩
    · cases m with
      | zero =>
        obtain ⟨q, hq, he⟩ := ih (some a) 0
        refine ⟨W q, PosD_mono (by simp) (PosD_W hq), ?_⟩
        simp only [K, if_neg hs]; rw [he, ZW_comm]
      | succ m =>
        obtain ⟨q1, hq1, he1⟩ := ih (some a) (m+1)
        obtain ⟨q2, hq2, he2⟩ := ih s m
        refine ⟨padd (padd (H s a m x) (W q1)) (Z q2), ?_, ?_⟩
        · simp only [List.length_cons]
          refine PosD_add (PosD_add (PosD_mono (by omega) (H_PosD x s a m hs)) (PosD_W hq1)) ?_
          exact PosD_Z hq2
        · simp only [K, if_neg hs]; rw [he1, he2, ← ZW_comm, Z_padd, Z_padd]

end PosWords

/-! ## H. boundedness, causality and the boundary values -/

theorem Causal_padd {p q : Poly} (hp : Causal p) (hq : Causal q) : Causal (padd p q) := by
  intro k hk; simp only [padd]; rw [hp k hk, hq k hk]; grind
theorem Bnd_padd {N : Nat} {p q : Poly} (hp : Bnd N p) (hq : Bnd N q) : Bnd N (padd p q) := by
  intro k hk; simp only [padd]; rw [hp k hk, hq k hk]; grind
theorem Bnd_mono {N N' : Nat} {p : Poly} (h : N ≤ N') (hp : Bnd N p) : Bnd N' p :=
  fun k hk => hp k (by omega)
theorem Bnd_Z {N : Nat} {p : Poly} (hp : Bnd N p) : Bnd (N+1) (Z p) := fun k hk => hp (k-1) (by omega)
theorem Bnd_W {N : Nat} {p : Poly} (hp : Bnd N p) : Bnd (N+1) (W p) := by
  intro k hk; simp only [W]; rw [hp k (by omega), hp (k-1) (by omega)]; grind
theorem Bnd_Dz {N : Nat} {p : Poly} (hp : Bnd N p) : Bnd N (Dz p) := by
  intro k hk; simp only [Dz]; rw [hp (k+1) (by omega)]; grind
theorem Causal_Z {p : Poly} (hp : Causal p) : Causal (Z p) := fun k hk => hp (k-1) (by omega)
theorem Causal_W {p : Poly} (hp : Causal p) : Causal (W p) := by
  intro k hk; simp only [W]; rw [hp k hk, hp (k-1) (by omega)]; grind
theorem Causal_Dz {p : Poly} (hp : Causal p) : Causal (Dz p) := by
  intro k hk; simp only [Dz]
  by_cases h : k = -1
  · subst h; simp only [Rat.intCast_neg, Rat.intCast_one]; grind
  · rw [hp (k+1) (by omega)]; grind

theorem PosD_bnd {N : Nat} {p : Poly} (hp : PosD N p) : Bnd N p := by
  obtain ⟨L, hL, rfl⟩ := hp; exact BSum_bnd N L hL
theorem PosD_causal {N : Nat} {p : Poly} (hp : PosD N p) : Causal p := by
  obtain ⟨L, _, rfl⟩ := hp; exact BSum_causal L

/-- `E1` is invariant under multiplication by `z` -/
theorem E1_Z (N : Nat) (p : Poly) (hc : Causal p) (hb : Bnd N p) : E1 (N+1) (Z p) = E1 (N+1) p := by
  unfold E1
  rw [fsum_succ_left N (fun k => Z p (k : Int))]
  have h0 : Z p ((0 : Nat) : Int) = 0 := by simp only [Z]; exact hc _ (by omega)
  have h1 : fsum (N+1) (fun k => p (k : Int)) = fsum N (fun k => p (k : Int)) + p (N : Int) := rfl
  have h2 : p (N : Int) = 0 := hb _ (by omega)
  have h3 : fsum N (fun k => Z p ((k + 1 : Nat) : Int)) = fsum N (fun k => p (k : Int)) := by
    apply fsum_congr; intro k _; simp only [Z]; congr 1; omega
  rw [h0, h3, h1, h2]; grind

/-- the value of `(1-z) p` at `z = 1` vanishes -/
theorem E1_W (N : Nat) (p : Poly) (hc : Causal p) (hb : Bnd N p) : E1 (N+1) (W p) = 0 := by
  rw [W_eq_sub, E1_sub, E1_Z N p hc hb]; grind

theorem E1_BSum_zero (N : Nat) (L : List (Nat × Nat)) (h : DegOK N L) (hb : ∀ ab, ab ∈ L → ab.2 ≠ 0) :
    E1 N (BSum L) = 0 := by
  induction L with
  | nil => unfold E1; simp only [BSum, pzero]; exact fsum_zero N
  | cons c L ih =>
    simp only [BSum]
    rw [E1_add, E1_mono c.2 N c.1 (h c (by simp)), if_neg (hb c (by simp)),
      ih (fun d hd => h d (by simp [hd])) (fun d hd => hb d (by simp [hd]))]
    grind

theorem BSum_at_zero_eq (L : List (Nat × Nat)) (h : ∀ ab, ab ∈ L → ab.1 ≠ 0) : BSum L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [BSum, padd]; rw [mono_at_zero, if_neg (h c (by simp)), ih (fun d hd => h d (by simp [hd]))]
    grind

end CF
namespace CF

/-! ## I. binomial coefficients -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_zero_lt : ∀ n k, n < k → choose n k = 0 := by
  intro n; induction n with
  | zero => intro k hk; cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => intro k hk; cases k with
    | zero => omega
    | succ k => simp only [choose]; rw [ih k (by omega), ih (k+1) (by omega)]

theorem choose_self : ∀ k, choose k k = 1 := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp only [choose]; rw [ih, choose_zero_lt k (k+1) (by omega)]

theorem choose_fact : ∀ n k, choose (n + k) k * fact k * fact n = fact (n + k) := by
  intro n; induction n with
  | zero => intro k; rw [Nat.zero_add, choose_self]; simp [fact]
  | succ n ihn =>
    intro k; induction k with
    | zero => simp [choose, fact]
    | succ k ihk =>
      have e1 : n + 1 + (k + 1) = (n + 1 + k) + 1 := by omega
      have e2 : n + 1 + k = n + (k + 1) := by omega
      have h2 : choose (n + 1 + k) (k + 1) * fact (k + 1) * fact n = fact (n + 1 + k) := by
        rw [e2]; exact ihn (k+1)
      clear ihn
      rw [e1]
      show (choose (n + 1 + k) k + choose (n + 1 + k) (k + 1)) * fact (k + 1) * fact (n + 1)
        = fact (n + 1 + k + 1)
      have f1 : fact (n + 1 + k + 1) = (n + 1 + k + 1) * fact (n + 1 + k) := rfl
      have f2 : fact (k + 1) = (k + 1) * fact k := rfl
      have f3 : fact (n + 1) = (n + 1) * fact n := rfl
      rw [f1, f2, f3]
      rw [f2] at h2
      rw [f3] at ihk
      generalize choose (n + 1 + k) k = A at *
      generalize choose (n + 1 + k) (k + 1) = B at *
      generalize fact (n + 1 + k) = F at *
      generalize fact k = fk at *
      generalize fact n = fn at *
      grind

/-- the dual weight as a Beta value: `t · B(t-1, r-1) = 1 / C(r+t-1, t)` -/
theorem weight_beta (t r : Nat) :
    ((t + 1 : Nat) : Rat) * beta t r = 1 / ((choose (r + 1 + (t + 1) - 1) (t + 1) : Nat) : Rat) := by
  have e : r + 1 + (t + 1) - 1 = r + (t + 1) := by omega
  rw [e, beta_closed r t]
  have hc := choose_fact r (t + 1)
  have e2 : r + (t + 1) = t + r + 1 := by omega
  have hc' : choose (r + (t + 1)) (t + 1) * fact (t + 1) * fact r = fact (t + r + 1) :=
    hc.trans (congrArg fact e2)
  have hcR : ((choose (r + (t + 1)) (t + 1) : Nat) : Rat) * ((fact (t + 1) : Nat) : Rat) * ((fact r : Nat) : Rat)
      = ((fact (t + r + 1) : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, hc']
  have ft : ((fact (t + 1) : Nat) : Rat) = ((t : Rat) + 1) * ((fact t : Nat) : Rat) := by
    simp only [fact, Rat.natCast_mul, Rat.natCast_add]; grind
  rw [ft] at hcR
  have hF : (0 : Rat) < ((fact (t + r + 1) : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
  have hA : (0 : Rat) < ((fact t : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
  have hB : (0 : Rat) < ((fact r : Nat) : Rat) := Rat.natCast_pos.mpr (fact_pos _)
  have ht : (0 : Rat) ≤ (t : Rat) := Rat.natCast_nonneg
  have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by simp [Rat.natCast_add]
  rw [hcast]
  generalize ((choose (r + (t + 1)) (t + 1) : Nat) : Rat) = C at *
  generalize ((fact (t + r + 1) : Nat) : Rat) = F at *
  generalize ((fact t : Nat) : Rat) = A at *
  generalize ((fact r : Nat) : Rat) = B at *
  have hC : C ≠ 0 := by intro h; rw [h] at hcR; grind
  have hF' : F ≠ 0 := by grind
  grind

/-! ## J. the main theorem -/

section Main
variable {α : Type} [DecidableEq α]

theorem Z_inj {p q : Poly} (h : Z p = Z q) : p = q := by
  funext k
  have := congrFun h (k + 1)
  simp only [Z, Int.add_sub_cancel] at this
  exact this

theorem W_inj {p q : Poly} (hp : Causal p) (hq : Causal q) (h : W p = W q) : p = q := by
  have hd : ∀ n : Nat, p n = q n := by
    intro n
    induction n with
    | zero =>
      have := congrFun h 0
      simp only [W] at this
      rw [hp (0 - 1) (by omega), hq (0 - 1) (by omega)] at this
      show p 0 = q 0
      grind
    | succ n ih =>
      have := congrFun h ((n : Int) + 1)
      simp only [W, Int.add_sub_cancel] at this
      have e : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [e]; grind
  funext k
  by_cases hk : k < 0
  · rw [hp k hk, hq k hk]
  · have : k = ((k.toNat : Nat) : Int) := by omega
    rw [this]; exact hd _

theorem Z_psmul (c : Rat) (p : Poly) : Z (psmul c p) = psmul c (Z p) := by funext k; simp [Z, psmul]
theorem W_psmul (c : Rat) (p : Poly) : W (psmul c p) = psmul c (W p) := by
  funext k; simp only [W, psmul]; grind
theorem Causal_psmul {c : Rat} {p : Poly} (hp : Causal p) : Causal (psmul c p) := by
  intro k hk; simp only [psmul]; rw [hp k hk]; grind

theorem g_zero_form : ∀ (x : List α) (s : Option α), ∃ r, g s 0 x = mono 0 r := by
  intro x; induction x with
  | nil => intro s; exact ⟨0, g_nil_zero s⟩
  | cons a x ih =>
    intro s
    by_cases hs : s = some a
    · subst hs; obtain ⟨r, hr⟩ := ih (some a); exact ⟨r, by rw [g_same, hr]⟩
    · obtain ⟨r, hr⟩ := ih (some a); exact ⟨r+1, by rw [g_diff_zero s a x hs, hr]; rfl⟩

theorem WL_fst (s : Option α) (m : Nat) (x : List α) : ∀ ab, ab ∈ WL s m x → ab.1 = m := by
  intro ab hab
  simp only [WL, List.mem_map] at hab
  obtain ⟨y, _, rfl⟩ := hab; rfl

theorem g_succ_at_zero (s : Option α) (m : Nat) (x : List α) : g s (m+1) x 0 = 0 :=
  BSum_at_zero_eq _ (fun ab hab => by rw [WL_fst s (m+1) x ab hab]; omega)

theorem WL_none_snd (m : Nat) (x : List α) (hm : m < x.length) :
    ∀ ab, ab ∈ WL none m x → ab.2 ≠ 0 := by
  intro ab hab
  simp only [WL, List.mem_map, List.mem_filter] at hab
  obtain ⟨y, ⟨_, hy⟩, rfl⟩ := hab
  simp at hy
  have hne : y ≠ [] := by intro h; subst h; simp at hy; omega
  have := runsFrom_none_pos y hne
  simp only; omega

theorem E1_g_none (N m : Nat) (x : List α) (hN : x.length + 1 ≤ N) (hm : m < x.length) :
    E1 N (g none m x) = 0 :=
  E1_BSum_zero N _ (fun ab hab => by have := WL_deg none m x ab hab; omega) (WL_none_snd m x hm)

theorem Cc_bnd (s : Option α) (x : List α) : ∀ m, Bnd (x.length + 1) (Cc s m x) := by
  intro m; induction m with
  | zero => exact PosD_bnd (g_PosD s 0 x)
  | succ m ih => exact Bnd_padd ih (PosD_bnd (g_PosD s (m+1) x))

theorem Cc_causal (s : Option α) (x : List α) : ∀ m, Causal (Cc s m x) := by
  intro m; induction m with
  | zero => exact PosD_causal (g_PosD s 0 x)
  | succ m ih => exact Causal_padd ih (PosD_causal (g_PosD s (m+1) x))

theorem Cc_at_zero (s : Option α) (x : List α) : ∀ m, Cc s m x 0 = 1 := by
  intro m; induction m with
  | zero =>
    obtain ⟨r, hr⟩ := g_zero_form x s
    simp only [Cc]; rw [hr, mono_at_zero]; simp
  | succ m ih => simp only [Cc, padd]; rw [ih, g_succ_at_zero]; grind

theorem Cc_E1 (N : Nat) (x : List α) (hN : x.length + 1 ≤ N) :
    ∀ m, m < x.length → E1 N (Cc none m x) = 0 := by
  intro m; induction m with
  | zero => intro hm; simp only [Cc]; exact E1_g_none N 0 x hN hm
  | succ m ih =>
    intro hm; simp only [Cc]; rw [E1_add, ih (by omega), E1_g_none N (m+1) x hN hm]; grind

theorem list_sum_smul {β : Type} (c : Rat) (L : List β) (f : β → Rat) :
    c * (L.map f).sum = (L.map (fun y => c * f y)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map, List.sum_cons]; rw [← ih]; grind

/-- the canonical enumeration of `D_t(x)` -/
def Dt (x : List α) (t : Nat) : List (List α) :=
  (canon none x).filter (fun y => y.length + t == x.length)

theorem Dt_mem (x : List α) (t : Nat) (y : List α) :
    y ∈ Dt x t ↔ (y.Sublist x ∧ y.length + t = x.length) := by
  simp only [Dt, List.mem_filter, canon_none_mem]; simp

theorem Dt_nodup (x : List α) (t : Nat) : (Dt x t).Nodup :=
  List.Pairwise.filter _ (canon_nodup x none)

/-- the closed-form dual weight `1 / C(r(y)+t-1, t)` -/
def wt (t : Nat) (y : List α) : Rat := 1 / ((choose (runs y + t - 1) t : Nat) : Rat)

/-- **Theorem 1** for the canonical enumeration. -/
theorem main_canon (x : List α) (t : Nat) (h1 : 1 ≤ t) (h2 : t < x.length) :
    1 ≤ ((Dt x t).map (wt t)).sum := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hn := h2
  -- the positivity certificate of K and the derivation identity
  obtain ⟨q, hq, hK⟩ := K_PosZ x none (t'+1)
  have hKe := K_eq x none (t'+1)
  rw [hK, Cm_succ] at hKe
  -- abbreviations
  have hCb : Bnd (x.length + 1) (Cc none t' x) := Cc_bnd none x t'
  have hCc : Causal (Cc none t' x) := Cc_causal none x t'
  -- g = z(1-z) * BSum Lg'
  have hg : g none (t'+1) x = Z (W (BSum ((Dt x (t'+1)).map (fun y => (t', runs y - 1))))) := by
    rw [← BSum_mapW, ← BSum_mapZ]
    unfold g WL
    congr 1
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro y hy
    have hy' : y ∈ Dt x (t'+1) := hy
    rw [Dt_mem] at hy'
    have hne : y ≠ [] := by intro h; subst h; simp at hy'; omega
    have := runsFrom_none_pos y hne
    simp only [Function.comp, runs]
    congr 1; omega
  -- q has no monomial with b = 0 (value at z = 1)
  obtain ⟨Lq, hLq, hqe⟩ := hq
  have hqb : ∀ ab, ab ∈ Lq → ab.2 ≠ 0 := by
    intro ab hab hb
    have hpos := E1_BSum_pos (x.length + 5) Lq (fun c hc => by have := hLq c hc; omega) ab hab hb
    rw [← hqe] at hpos
    have hqbnd : Bnd (x.length + 4) q := by rw [hqe]; exact BSum_bnd _ _ (fun c hc => by have := hLq c hc; omega)
    have hqc : Causal q := by rw [hqe]; exact BSum_causal Lq
    have hE : E1 (x.length + 4 + 1) (Z q) = E1 (x.length + 4 + 1) q := E1_Z _ q hqc hqbnd
    rw [hKe] at hE
    rw [E1_add, E1_smul, E1_g_none _ (t'+1) x (by omega) hn] at hE
    have hDb : Bnd (x.length + 3) (W (Dz (Cc none t' x))) :=
      Bnd_mono (by omega) (Bnd_W (Bnd_Dz hCb))
    have hDc : Causal (W (Dz (Cc none t' x))) := Causal_W (Causal_Dz hCc)
    have hDb' : Bnd (x.length + 4) (W (Dz (Cc none t' x))) := Bnd_mono (by omega) hDb
    rw [E1_Z _ _ hDc hDb'] at hE
    have hW0 : E1 (x.length + 3 + 1 + 1) (W (Dz (Cc none t' x))) = 0 := by
      have := E1_W (x.length + 4) (Dz (Cc none t' x)) (Causal_Dz hCc) (Bnd_mono (by omega) (Bnd_Dz hCb))
      exact this
    have e : x.length + 4 + 1 = x.length + 3 + 1 + 1 := by omega
    rw [e] at hE
    rw [hW0] at hE
    have e2 : x.length + 3 + 1 + 1 = x.length + 5 := by omega
    rw [e2] at hE
    grind
  -- q = (1-z) * BSum Lq''
  let Lq2 := Lq.map (fun ab => (ab.1, ab.2 - 1))
  have hq2 : q = W (BSum Lq2) := by
    rw [hqe, ← BSum_mapW]
    congr 1
    simp only [Lq2, List.map_map]
    conv => lhs; rw [← List.map_id Lq]
    apply List.map_congr_left
    intro ab hab
    have h1 := hqb ab hab
    obtain ⟨a1, a2⟩ := ab
    simp only [Function.comp, id] at h1 ⊢
    have h3 : a2 - 1 + 1 = a2 := by omega
    rw [h3]
  -- cancel z(1-z)
  rw [hg, hq2] at hKe
  rw [← Z_psmul, ← W_psmul, ← Z_padd, ← W_padd] at hKe
  have hKe2 := Z_inj hKe
  have hcaus1 : Causal (BSum Lq2) := BSum_causal Lq2
  have hcaus2 : Causal (padd (psmul ((t' + 1 : Nat) : Rat) (BSum ((Dt x (t'+1)).map (fun y => (t', runs y - 1)))))
      (Dz (Cc none t' x))) := Causal_padd (Causal_psmul (BSum_causal _)) (Causal_Dz hCc)
  have hEq := W_inj hcaus1 hcaus2 hKe2
  -- integrate
  have hI := congrArg (I (x.length + 5)) hEq
  rw [I_add, I_smul, I_Dz _ _ (Bnd_mono (by omega) hCb), Cc_at_zero,
    Cc_E1 (x.length + 5) x (by omega) t' (by omega)] at hI
  have hdeg2 : DegOK (x.length + 5) Lq2 := by
    intro ab hab
    simp only [Lq2, List.mem_map] at hab
    obtain ⟨c, hc, rfl⟩ := hab
    have := hLq c hc; simp only; omega
  have hdegg : DegOK (x.length + 5) ((Dt x (t'+1)).map (fun y => (t', runs y - 1))) := by
    intro ab hab
    simp only [List.mem_map] at hab
    obtain ⟨y, hy, rfl⟩ := hab
    rw [Dt_mem] at hy
    have := runsFrom_le y none
    simp only [runs]; omega
  rw [I_BSum _ _ hdeg2, I_BSum _ _ hdegg] at hI
  have hnn := sum_beta_nonneg Lq2
  -- identify the weights
  have hw : ((t' + 1 : Nat) : Rat) * (((Dt x (t'+1)).map (fun y => (t', runs y - 1))).map
      (fun ab => beta ab.1 ab.2)).sum = ((Dt x (t'+1)).map (wt (t'+1))).sum := by
    rw [List.map_map, list_sum_smul]
    congr 1
    apply List.map_congr_left
    intro y hy
    rw [Dt_mem] at hy
    have hne : y ≠ [] := by intro h; subst h; simp at hy; omega
    have hr := runsFrom_none_pos y hne
    simp only [Function.comp, wt]
    obtain ⟨r', hr'⟩ : ∃ r', runs y = r' + 1 := ⟨runs y - 1, by simp only [runs]; omega⟩
    rw [hr']
    simp only [Nat.add_sub_cancel]
    exact weight_beta t' r'
  rw [hw] at hI
  grind

/-- **Theorem 1 (closed-form Kulkarni–Kiyavash dual inequality).**
For every alphabet, every `t ≥ 1` and every word `x` with `|x| > t`, and for ANY duplicate-free
list `L` enumerating exactly the subsequences of `x` of length `|x| - t` (i.e. the set `D_t(x)`):
`Σ_{y ∈ L} 1 / C(r(y)+t-1, t) ≥ 1`. -/
theorem closed_form_dual (x : List α) (t : Nat) (h1 : 1 ≤ t) (h2 : t < x.length)
    (L : List (List α)) (hnd : L.Nodup)
    (hmem : ∀ y, y ∈ L ↔ (y.Sublist x ∧ y.length + t = x.length)) :
    1 ≤ (L.map (fun y => 1 / ((choose (runs y + t - 1) t : Nat) : Rat))).sum := by
  have hperm : L.Perm (Dt x t) := by
    rw [List.perm_ext_iff_of_nodup hnd (Dt_nodup x t)]
    intro y; rw [hmem, Dt_mem]
  have hsum : ∀ (l1 l2 : List (List α)), l1.Perm l2 → (l1.map (wt t)).sum = (l2.map (wt t)).sum := by
    intro l1 l2 p
    induction p with
    | nil => rfl
    | cons a _ ih => simp only [List.map, List.sum_cons]; rw [ih]
    | swap a b l => simp only [List.map, List.sum_cons]; grind
    | trans _ _ ih1 ih2 => rw [ih1, ih2]
  have := main_canon x t h1 h2
  rw [← hsum L (Dt x t) hperm] at this
  exact this

end Main

end CF
namespace CF

/-! ## K. the code-size bound (weak LP duality) -/

section Code
variable {α : Type} [DecidableEq α]

theorem wt_nonneg (t : Nat) (y : List α) : 0 ≤ wt t y := by
  unfold wt
  generalize choose (runs y + t - 1) t = c
  by_cases hc : c = 0
  · subst hc
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0, Rat.div_def, Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
  · have hpos : (0 : Rat) < (c : Rat) := Rat.natCast_pos.mpr (by omega)
    rw [Rat.div_def]; have := Rat.inv_pos.mpr hpos; grind

theorem perm_sum_wt (t : Nat) (l1 l2 : List (List α)) (p : l1.Perm l2) :
    (l1.map (wt t)).sum = (l2.map (wt t)).sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [List.map, List.sum_cons]; rw [ih]
  | swap a b l => simp only [List.map, List.sum_cons]; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem filter_sum_le (t : Nat) (p : List α → Bool) (Y : List (List α)) :
    ((Y.filter p).map (wt t)).sum ≤ (Y.map (wt t)).sum := by
  induction Y with
  | nil => simp
  | cons a Y ih =>
    have ha := wt_nonneg t a
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]; simp only [List.map, List.sum_cons]; grind
    · rw [List.filter_cons_of_neg hp]; simp only [List.map, List.sum_cons]; grind

theorem sum_le_of_subset (t : Nat) (l Y : List (List α)) (hl : l.Nodup) (hY : Y.Nodup)
    (hsub : ∀ y, y ∈ l → y ∈ Y) : (l.map (wt t)).sum ≤ (Y.map (wt t)).sum := by
  have hperm : l.Perm (Y.filter (fun y => decide (y ∈ l))) := by
    rw [List.perm_ext_iff_of_nodup hl (List.Pairwise.filter _ hY)]
    intro y; simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨hsub y h, h⟩
    · intro h; exact h.2
  rw [perm_sum_wt t _ _ hperm]
  exact filter_sum_le t _ Y

theorem sum_flatMap_wt (t : Nat) (C : List (List α)) (f : List α → List (List α)) :
    ((C.flatMap f).map (wt t)).sum = (C.map (fun x => ((f x).map (wt t)).sum)).sum := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    simp only [List.flatMap_cons, List.map_append, List.map, List.sum_cons]
    rw [List.sum_append, ih]

/-- **Theorem 2 (code-size bound).** If `C` is a list of distinct words of length `n` such that no two
of them share a subsequence of length `n - t` (a `t`-deletion-correcting code), and `Y` is any
duplicate-free list containing every word of length `n - t`, then `|C| ≤ Σ_{y ∈ Y} 1/C(r(y)+t-1, t)`. -/
theorem code_bound (n t : Nat) (h1 : 1 ≤ t) (h2 : t < n) (C : List (List α)) (hC : C.Nodup)
    (hlen : ∀ x, x ∈ C → x.length = n)
    (hdisj : ∀ x, x ∈ C → ∀ x', x' ∈ C → x ≠ x' →
      ∀ y : List α, y.length + t = n → y.Sublist x → y.Sublist x' → False)
    (Y : List (List α)) (hY : Y.Nodup) (hYall : ∀ y : List α, y.length + t = n → y ∈ Y) :
    (C.length : Rat) ≤ (Y.map (wt t)).sum := by
  -- each codeword contributes at least 1
  have hcount : (C.length : Rat) ≤ (C.map (fun x => ((Dt x t).map (wt t)).sum)).sum := by
    clear hC hdisj
    induction C with
    | nil => simp
    | cons a C ih =>
      have ha := main_canon a t h1 (by rw [hlen a (by simp)]; exact h2)
      have := ih (fun x hx => hlen x (by simp [hx]))
      simp only [List.length_cons, List.map, List.sum_cons, Rat.natCast_add]
      grind
  rw [← sum_flatMap_wt] at hcount
  have hnd : (C.flatMap (fun x => Dt x t)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun x _ => Dt_nodup x t, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hC
    intro x x' hx hx' hne y hy y' hy' hyy
    subst hyy
    rw [Dt_mem] at hy hy'
    exact hdisj x hx x' hx' hne y (by rw [← hlen x hx]; exact hy.2) hy.1 hy'.1
  have hsub : ∀ y, y ∈ C.flatMap (fun x => Dt x t) → y ∈ Y := by
    intro y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [Dt_mem] at hyx
    exact hYall y (by rw [← hlen x hx]; exact hyx.2)
  have := sum_le_of_subset t _ Y hnd hY hsub
  grind

end Code

/-! ## sanity checks of the definitions (kernel-evaluated, no `native_decide`) -/

example : runs [0, 0, 1, 1, 0] = 3 := by decide
example : runs ([] : List Nat) = 0 := by decide
example : (Dt [0, 1, 0] 1) = [[0, 1], [0, 0], [1, 0]] := by decide
example : (Dt [0, 0, 1, 1] 2).length = 3 := by decide
example : choose 5 2 = 10 := by decide

end CF

#print axioms CF.closed_form_dual
#print axioms CF.code_bound

/-! ############################################################################################
  ## L. Track 7 extension (`final_audit/`): the exact closed-form evaluation over `[q]^{n-t}`
  ##    and the integer headline theorem `closed_form_deletion_bound`.
  ##
  ## Everything above this line is a byte-for-byte copy of `theory_proof/ClosedForm.lean`.
  ## Everything below is new.  Pure Lean 4 core (v4.33.1): no Mathlib, no `sorry`,
  ## no `native_decide`, no `bv_decide`, no `axiom`.
  ############################################################################################ -/

/-- Binomial coefficient by Pascal's rule.  Core Lean 4 has no `Nat.choose`; this is the same
recursion (and the same name) as Mathlib's `Nat.choose`. -/
def Nat.choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => Nat.choose n k + Nat.choose n (k+1)

namespace CF

theorem choose_eq_nat : ∀ n k, choose n k = Nat.choose n k := by
  intro n; induction n with
  | zero => intro k; cases k <;> rfl
  | succ n ih => intro k; cases k with
    | zero => rfl
    | succ k => simp only [choose, Nat.choose, ih]

theorem nchoose_lt (n k : Nat) (h : n < k) : Nat.choose n k = 0 := by
  rw [← choose_eq_nat]; exact choose_zero_lt n k h

theorem nchoose_zero (n : Nat) : Nat.choose n 0 = 1 := by cases n <;> rfl

theorem nchoose_fact (n k : Nat) : Nat.choose (n + k) k * fact k * fact n = fact (n + k) := by
  rw [← choose_eq_nat]; exact choose_fact n k

theorem nchoose_pos (n k : Nat) (h : k ≤ n) : 0 < Nat.choose n k := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + k := ⟨n - k, by omega⟩
  have hf := nchoose_fact a k
  have hp := fact_pos (a + k)
  cases hc : Nat.choose (a + k) k with
  | zero => rw [hc] at hf; simp at hf; omega
  | succ c => omega

/-- "subset of a subset": `C(L,r) C(L+t,t) = C(L+t,r+t) C(r+t,t)` for `r ≤ L`. -/
theorem choose_mul_choose (L t r : Nat) (h : r ≤ L) :
    Nat.choose L r * Nat.choose (L + t) t = Nat.choose (L + t) (r + t) * Nat.choose (r + t) t := by
  obtain ⟨a, rfl⟩ : ∃ a, L = a + r := ⟨L - r, by omega⟩
  have f1 := nchoose_fact a r
  have f2 := nchoose_fact (a + r) t
  have f3 := nchoose_fact a (r + t)
  have f4 := nchoose_fact r t
  have e : a + (r + t) = a + r + t := by omega
  rw [e] at f3
  have hr := fact_pos r
  have ht := fact_pos t
  have ha := fact_pos a
  have hM : 0 < fact r * fact t * fact a := Nat.mul_pos (Nat.mul_pos hr ht) ha
  apply Nat.eq_of_mul_eq_mul_right hM
  generalize Nat.choose (a + r) r = C1 at *
  generalize Nat.choose (a + r + t) t = C2 at *
  generalize Nat.choose (a + r + t) (r + t) = C3 at *
  generalize Nat.choose (r + t) t = C4 at *
  generalize fact (a + r + t) = F at *
  generalize fact (a + r) = G at *
  generalize fact (r + t) = R at *
  generalize fact r = fr at *
  generalize fact t = ft at *
  generalize fact a = fa at *
  have l1 : C1 * C2 * (fr * ft * fa) = (C1 * fr * fa) * (C2 * ft) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have l2 : C3 * C4 * (fr * ft * fa) = (C3 * fa) * (C4 * ft * fr) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [l1, l2, f1, f4]
  have l3 : G * (C2 * ft) = C2 * ft * G := Nat.mul_comm _ _
  have l4 : C3 * fa * R = C3 * R * fa := by
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm fa R]
  rw [l3, l4, f2, f3]

/-! ### L1. list sums -/

theorem lsum_flatMap {β γ : Type} (l : List β) (f : β → List γ) (h : γ → Rat) :
    ((l.flatMap f).map h).sum = (l.map (fun x => ((f x).map h).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.map, List.sum_cons]
    rw [List.sum_append, ih]

theorem lsum_const {β : Type} (l : List β) (c : Rat) :
    (l.map (fun _ => c)).sum = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map, List.sum_cons, List.length_cons, ih, Rat.natCast_add]
    grind

theorem lsum_ite {β : Type} [DecidableEq β] (l : List β) (b : β) (u v : Rat) :
    (l.map (fun a => if a = b then u else v)).sum
      = (l.length : Rat) * v + (l.count b : Rat) * (u - v) := by
  induction l with
  | nil => simp <;> grind
  | cons a l ih =>
    simp only [List.map, List.sum_cons, List.length_cons, List.count_cons, ih, Rat.natCast_add]
    by_cases h : a = b
    · subst h; simp; grind
    · simp [h]; grind

theorem fin_sum_ite (q : Nat) (b : Fin q) (u v : Rat) :
    ((List.finRange q).map (fun a => if a = b then u else v)).sum
      = u + ((q - 1 : Nat) : Rat) * v := by
  rw [lsum_ite, List.length_finRange, (List.nodup_finRange q).count, if_pos (List.mem_finRange b)]
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by have := b.isLt; omega⟩
  simp only [Nat.add_sub_cancel, Rat.natCast_add]
  grind

/-! ### L2. all words of length `L` over `Fin q` -/

/-- The list of all words of length `L` over the alphabet `Fin q`. -/
def allWords (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | L+1 => (allWords q L).flatMap (fun y => (List.finRange q).map (fun a => a :: y))

theorem mem_allWords (q : Nat) : ∀ (L : Nat) (y : List (Fin q)), y ∈ allWords q L ↔ y.length = L := by
  intro L; induction L with
  | zero => intro y; cases y <;> simp [allWords]
  | succ L ih =>
    intro y; cases y with
    | nil => simp [allWords]
    | cons a y => simp [allWords, List.mem_flatMap, ih]

theorem nodup_allWords (q : Nat) : ∀ L, (allWords q L).Nodup := by
  intro L; induction L with
  | zero => simp [allWords]
  | succ L ih =>
    unfold List.Nodup
    simp only [allWords]
    rw [List.pairwise_flatMap]
    refine ⟨fun y _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab heq => hab (by injection heq)) (List.nodup_finRange q)
    · refine List.Pairwise.imp ?_ ih
      intro y y' hne z hz z' hz' hzz
      simp only [List.mem_map] at hz hz'
      obtain ⟨a, _, rfl⟩ := hz
      obtain ⟨a', _, rfl⟩ := hz'
      injection hzz with _ h2
      exact hne h2

theorem allWords_sum (q L : Nat) (h : List (Fin q) → Rat) :
    ((allWords q (L+1)).map h).sum
      = ((allWords q L).map (fun y => ((List.finRange q).map (fun a => h (a :: y))).sum)).sum := by
  simp only [allWords]
  rw [lsum_flatMap]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [List.map_map]
  rfl

theorem allWords_card (q : Nat) : ∀ L, ((allWords q L).map (fun _ => (1 : Rat))).sum = ((q ^ L : Nat) : Rat) := by
  intro L; induction L with
  | zero => simp [allWords] <;> grind
  | succ L ih =>
    rw [allWords_sum]
    simp only [lsum_const, List.length_finRange]
    rw [lsum_const] at ih
    rw [Nat.pow_succ, Rat.natCast_mul, ← ih]
    grind

/-! ### L3. counting words by their number of runs -/

section RunsCount
variable {α : Type} [DecidableEq α]

theorem runs_single (a : α) : runs [a] = 1 := by simp [runs, runsFrom]

theorem runs_cons_cons (a b : α) (y : List α) :
    runs (a :: b :: y) = runs (b :: y) + (if a = b then 0 else 1) := by
  simp only [runs, runsFrom]
  by_cases h : a = b
  · subst h; simp
  · have : ¬ (some a = some b) := by simp [h]
    simp [h]; omega

end RunsCount

/-- `cw q L r = q (q-1)^r C(L, r)`: the number of words of length `L+1` over `[q]` with `r+1` runs. -/
def cw (q L r : Nat) : Nat := q * (q - 1) ^ r * Nat.choose L r

theorem cw_zero (q L : Nat) : cw q L 0 = q := by simp [cw, nchoose_zero]

theorem cw_big (q L : Nat) : cw q L (L+1) = 0 := by simp [cw, nchoose_lt L (L+1) (by omega)]

theorem cw_succ (q L s : Nat) : cw q (L+1) (s+1) = cw q L s * (q - 1) + cw q L (s+1) := by
  simp only [cw, Nat.choose, Nat.pow_succ]
  generalize q - 1 = d
  generalize d ^ s = D
  generalize Nat.choose L s = A
  generalize Nat.choose L (s+1) = B
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]

/-- **Run-count summation.**  For every `g : ℕ → ℚ`,
`Σ_{y ∈ [q]^{L+1}} g(r(y)) = Σ_{r=0}^{L} q (q-1)^r C(L,r) · g(r+1)`. -/
theorem sum_runs (q : Nat) : ∀ (L : Nat) (g : Nat → Rat),
    ((allWords q (L+1)).map (fun y => g (runs y))).sum
      = fsum (L+1) (fun r => (cw q L r : Rat) * g (r+1)) := by
  intro L
  induction L with
  | zero =>
    intro g
    rw [allWords_sum]
    simp only [allWords, List.map, List.sum_cons, List.sum_nil, runs_single, lsum_const,
      List.length_finRange, fsum, cw_zero]
    grind
  | succ L ih =>
    intro g
    rw [allWords_sum]
    have hinner : ∀ y, y ∈ allWords q (L+1) →
        ((List.finRange q).map (fun a => g (runs (a :: y)))).sum
          = g (runs y) + ((q - 1 : Nat) : Rat) * g (runs y + 1) := by
      intro y hy
      rw [mem_allWords] at hy
      match y, hy with
      | b :: y', _ =>
        have : (fun a => g (runs (a :: b :: y'))) =
            (fun a => if a = b then g (runs (b :: y')) else g (runs (b :: y') + 1)) := by
          funext a; rw [runs_cons_cons]; by_cases h : a = b <;> simp [h]
        rw [this, fin_sum_ite]
    rw [List.map_congr_left hinner]
    rw [ih (fun r => g r + ((q - 1 : Nat) : Rat) * g (r + 1))]
    have e1 : fsum (L+1) (fun r => (cw q L r : Rat) * (g (r+1) + ((q - 1 : Nat) : Rat) * g (r+1+1)))
        = fsum (L+1) (fun r => (cw q L r : Rat) * g (r+1))
          + fsum (L+1) (fun r => (cw q L r : Rat) * ((q - 1 : Nat) : Rat) * g (r+1+1)) := by
      rw [← fsum_add]; apply fsum_congr; intro k _; grind
    have e2 : fsum (L+1) (fun s => (cw q (L+1) (s+1) : Rat) * g (s+1+1))
        = fsum (L+1) (fun r => (cw q L r : Rat) * ((q - 1 : Nat) : Rat) * g (r+1+1))
          + fsum (L+1) (fun s => (cw q L (s+1) : Rat) * g (s+1+1)) := by
      rw [← fsum_add]; apply fsum_congr; intro k _
      rw [cw_succ, Rat.natCast_add, Rat.natCast_mul]; grind
    have e3 : fsum (L+1) (fun r => (cw q L r : Rat) * g (r+1))
        = (cw q L 0 : Rat) * g (0+1) + fsum L (fun s => (cw q L (s+1) : Rat) * g (s+1+1)) :=
      fsum_succ_left _ _
    have e4 : fsum (L+1) (fun s => (cw q L (s+1) : Rat) * g (s+1+1))
        = fsum L (fun s => (cw q L (s+1) : Rat) * g (s+1+1)) := by
      simp only [fsum]; rw [cw_big]; simp <;> grind
    rw [e1, fsum_succ_left (L+1) (fun r => (cw q (L+1) r : Rat) * g (r+1)), e2, e3, e4, cw_zero, cw_zero]
    grind

/-! ### L4. the closed-form evaluation of the dual sum -/

/-- `(q-1)^t C(L+t, t) · Σ_{y ∈ [q]^{L+1}} 1/C(r(y)+t-1, t) = Σ_{r=0}^{L} q (q-1)^{r+t} C(L+t, r+t)`. -/
theorem sum_wt_allWords (q t L : Nat) :
    ((((q - 1) ^ t * Nat.choose (L + t) t : Nat)) : Rat) * ((allWords q (L+1)).map (wt t)).sum
      = fsum (L+1) (fun r => ((q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t) : Nat) : Rat)) := by
  have hw : (allWords q (L+1)).map (wt t)
      = (allWords q (L+1)).map (fun y => (fun r => 1 / ((Nat.choose (r + t - 1) t : Nat) : Rat)) (runs y)) := by
    apply List.map_congr_left; intro y _; simp only [wt, choose_eq_nat]
  rw [hw, sum_runs q L (fun r => 1 / ((Nat.choose (r + t - 1) t : Nat) : Rat)), ← fsum_smul]
  apply fsum_congr
  intro r hr
  have er : r + 1 + t - 1 = r + t := by omega
  simp only [er]
  have hid := choose_mul_choose L t r (by omega)
  have hpos := nchoose_pos (r + t) t (by omega)
  have hnat : ((q - 1) ^ t * Nat.choose (L + t) t) * cw q L r
      = (q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t)) * Nat.choose (r + t) t := by
    simp only [cw, Nat.pow_add]
    generalize (q - 1) ^ t = P at *
    generalize (q - 1) ^ r = Q at *
    generalize Nat.choose L r = C1 at *
    generalize Nat.choose (L + t) t = C2 at *
    generalize Nat.choose (L + t) (r + t) = C3 at *
    generalize Nat.choose (r + t) t = C4 at *
    have : P * C2 * (q * Q * C1) = q * Q * P * (C1 * C2) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [this, hid]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have hR : ((((q - 1) ^ t * Nat.choose (L + t) t : Nat)) : Rat) * (cw q L r : Rat)
      = ((q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t) : Nat) : Rat) * ((Nat.choose (r + t) t : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_mul, hnat]
  have hC : ((Nat.choose (r + t) t : Nat) : Rat) ≠ 0 := by
    intro h; have := Rat.natCast_pos.mpr hpos; rw [h] at this; exact absurd this (by decide)
  generalize ((((q - 1) ^ t * Nat.choose (L + t) t : Nat)) : Rat) = K at *
  generalize ((q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t) : Nat) : Rat) = N at *
  generalize ((Nat.choose (r + t) t : Nat) : Rat) = C4 at *
  generalize (cw q L r : Rat) = X at *
  grind

theorem fsum_split (a : Nat) (f : Nat → Rat) : ∀ b,
    fsum (a + b) f = fsum a f + fsum b (fun r => f (a + r)) := by
  intro b; induction b with
  | zero => simp only [Nat.add_zero, fsum]; grind
  | succ b ih => rw [← Nat.add_assoc]; simp only [fsum]; rw [ih]; grind

/-- binomial bookkeeping: `Σ_{r=0}^{L} q(q-1)^{r+t}C(L+t,r+t) + q Σ_{j<t}(q-1)^j C(L+t,j) = q^{L+1+t}`
(proved by counting all words of length `L+t+1` by runs). -/
theorem binom_split (q t L : Nat) :
    fsum (L+1) (fun r => ((q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t) : Nat) : Rat))
      + (q : Rat) * fsum t (fun j => (((q - 1) ^ j * Nat.choose (L + t) j : Nat) : Rat))
      = ((q ^ (L + 1 + t) : Nat) : Rat) := by
  have hc := allWords_card q (L + t + 1)
  have hr := sum_runs q (L + t) (fun _ => 1)
  rw [hr] at hc
  have e : L + t + 1 = L + 1 + t := by omega
  rw [e] at hc
  rw [← hc]
  have e2 : L + 1 + t = t + (L + 1) := by omega
  rw [e2, fsum_split t _ (L+1), ← fsum_smul]
  have h1 : fsum t (fun j => (cw q (L + t) j : Rat) * 1)
      = fsum t (fun j => (q : Rat) * (((q - 1) ^ j * Nat.choose (L + t) j : Nat) : Rat)) := by
    apply fsum_congr; intro j _
    simp only [cw, Rat.natCast_mul]; grind
  have h2 : fsum (L+1) (fun r => (cw q (L + t) (t + r) : Rat) * 1)
      = fsum (L+1) (fun r => ((q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t) : Nat) : Rat)) := by
    apply fsum_congr; intro j _
    simp only [cw, Nat.add_comm t j]; grind
  rw [h1, h2]; grind

/-- **Kulkarni–Kiyavash Lemma 4.2, exact closed form (q-ary).**  For `q ≥ 2`, `t ≥ 1`, `n > t`, and for
ANY duplicate-free list `Y` enumerating exactly the words of length `n - t` over `Fin q`:
`Σ_{y ∈ Y} 1/C(r(y)+t-1, t) = (q^n - q Σ_{j<t} (q-1)^j C(n-1,j)) / ((q-1)^t C(n-1,t))`. -/
theorem kk_closed_form_sum (q n t : Nat) (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    (Y : List (List (Fin q))) (hY : Y.Nodup) (hmem : ∀ y, y ∈ Y ↔ y.length = n - t) :
    (Y.map (fun y => 1 / ((Nat.choose (runs y + t - 1) t : Nat) : Rat))).sum
      = (((q ^ n : Nat) : Rat) - (q : Rat) * fsum t (fun j => (((q - 1) ^ j * Nat.choose (n - 1) j : Nat) : Rat)))
        / ((((q - 1) ^ t * Nat.choose (n - 1) t : Nat)) : Rat) := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 + t := ⟨n - t - 1, by omega⟩
  have e1 : L + 1 + t - 1 = L + t := by omega
  have e2 : L + 1 + t - t = L + 1 := by omega
  rw [e1]
  have hperm : Y.Perm (allWords q (L+1)) := by
    rw [List.perm_ext_iff_of_nodup hY (nodup_allWords q (L+1))]
    intro y; rw [hmem, mem_allWords, e2]
  have hY' : (Y.map (fun y => 1 / ((Nat.choose (runs y + t - 1) t : Nat) : Rat))) = Y.map (wt t) := by
    apply List.map_congr_left; intro y _; simp only [wt, choose_eq_nat]
  rw [hY', perm_sum_wt t _ _ hperm]
  have hs := sum_wt_allWords q t L
  have hb := binom_split q t L
  have hK : 0 < (q - 1) ^ t * Nat.choose (L + t) t :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (nchoose_pos (L + t) t (by omega))
  have hK' : ((((q - 1) ^ t * Nat.choose (L + t) t : Nat)) : Rat) ≠ 0 := by
    intro h; have := Rat.natCast_pos.mpr hK; rw [h] at this; exact absurd this (by decide)
  generalize ((((q - 1) ^ t * Nat.choose (L + t) t : Nat)) : Rat) = K at *
  generalize ((allWords q (L+1)).map (wt t)).sum = S at *
  generalize fsum (L+1) (fun r => ((q * (q - 1) ^ (r + t) * Nat.choose (L + t) (r + t) : Nat) : Rat)) = A at *
  grind

theorem foldl_eq_fsum (f : Nat → Nat) : ∀ t,
    (((List.range t).foldl (fun acc j => acc + f j) 0 : Nat) : Rat) = fsum t (fun j => (f j : Rat)) := by
  intro t; induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl, fsum, Rat.natCast_add, ih]

end CF

/-! ### L5. the integer headline theorem -/

/-- `C` is a `q`-ary `t`-deletion-correcting code of length `n`: a duplicate-free list of words of
length `n` over `Fin q` such that no two distinct codewords have a common subsequence of length `n - t`
(i.e. their deletion balls `D_t` are pairwise disjoint). -/
def IsQaryDeletionCode (q n t : Nat) (C : List (List (Fin q))) : Prop :=
  C.Nodup ∧ (∀ x, x ∈ C → x.length = n) ∧
  (∀ x, x ∈ C → ∀ x', x' ∈ C → x ≠ x' →
    ∀ y : List (Fin q), y.length + t = n → y.Sublist x → y.Sublist x' → False)

/-- **Exact integer closed-form deletion bound** (all `q ≥ 2`, `t ≥ 1`, `n > t`):
`(q-1)^t C(n-1,t) |C| ≤ q^n - q Σ_{j<t} (q-1)^j C(n-1,j)`. -/
theorem closed_form_deletion_bound
    (q n t : Nat) (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    (C : List (List (Fin q))) (hC : IsQaryDeletionCode q n t C) :
    (q - 1) ^ t * Nat.choose (n - 1) t * C.length ≤
      q ^ n - q * (List.range t).foldl (fun acc j => acc + (q - 1) ^ j * Nat.choose (n - 1) j) 0 := by
  -- note: `hq` is not needed (for q ≤ 1 the left side is 0); it is kept to match the stated theorem
  have _hq1 : 1 ≤ q := Nat.le_of_succ_le hq
  obtain ⟨hnd, hlen, hdisj⟩ := hC
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 + t := ⟨n - t - 1, by omega⟩
  have hcb := CF.code_bound (L + 1 + t) t ht hnt C hnd hlen hdisj (CF.allWords q (L+1))
    (CF.nodup_allWords q (L+1)) (fun y hy => (CF.mem_allWords q (L+1) y).mpr (by omega))
  have hs := CF.sum_wt_allWords q t L
  have hb := CF.binom_split q t L
  have hf := CF.foldl_eq_fsum (fun j => (q - 1) ^ j * Nat.choose (L + t) j) t
  have e1 : L + 1 + t - 1 = L + t := by omega
  rw [e1]
  have hK : (0 : Rat) ≤ ((((q - 1) ^ t * Nat.choose (L + t) t : Nat)) : Rat) := Rat.natCast_nonneg
  have hmul := Rat.mul_le_mul_of_nonneg_left hcb hK
  generalize (List.range t).foldl (fun acc j => acc + (q - 1) ^ j * Nat.choose (L + t) j) 0 = F at *
  generalize (q - 1) ^ t * Nat.choose (L + t) t = K at *
  have key : ((K * C.length + q * F : Nat) : Rat) ≤ ((q ^ (L + 1 + t) : Nat) : Rat) := by
    rw [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul, hf]
    grind
  have key' : K * C.length + q * F ≤ q ^ (L + 1 + t) := Rat.natCast_le_natCast.mp key
  omega

/-! ### L6. sanity checks (kernel-evaluated `decide`, no `native_decide`) -/

example : Nat.choose 5 2 = 10 := by decide
example : (CF.allWords 3 2).length = 9 := by decide
example : CF.cw 2 3 1 = 6 := by decide

#print axioms CF.choose_mul_choose
#print axioms CF.sum_runs
#print axioms CF.kk_closed_form_sum
#print axioms closed_form_deletion_bound

/-! ############################################################################################
  ## M. Corollary 3 (local deletion-ball inequality), formalized:
  ##      (t+1) · |D_{t+1}(x)|  ≤  Σ_{y ∈ D_t(x)} (r(y) + t)      for every word x and t ≥ 1.
  ##
  ## Proof (CLOSED_FORM_THEOREM.md §6): `K_PosZ` + `K_eq` say
  ##     z · q = M_t(x; z) = t·P(T=t) + z(1-z)·(d/dz) P(T ≤ t-1)
  ## with q a nonnegative combination of Bernstein monomials z^a(1-z)^b.  By total probability
  ## (`Cc_total`) every coefficient of M_t of index ≤ t vanishes, so every Bernstein term of q has
  ## a ≥ t, hence the z^t-coefficient of q is ≥ 0; this coefficient equals
  ##     Σ_{y ∈ D_t} (r(y) + t) − (t+1)·|D_{t+1}|.
  ############################################################################################ -/

namespace CF

/-! ### M1. low-order coefficients of Bernstein monomials -/

theorem mono_lt (a : Nat) : ∀ (b : Nat) (k : Int), k < (a : Int) → mono a b k = 0 := by
  intro b; induction b with
  | zero => intro k hk; simp only [mono]; rw [if_neg (by omega)]
  | succ b ih => intro k hk; simp only [mono, W]; rw [ih k hk, ih (k-1) (by omega)]; grind

theorem mono_eq (a : Nat) : ∀ (b : Nat), mono a b (a : Int) = 1 := by
  intro b; induction b with
  | zero => simp [mono]
  | succ b ih => simp only [mono, W]; rw [ih, mono_lt a b ((a : Int) - 1) (by omega)]; grind

theorem mono_next (a : Nat) : ∀ (b : Nat), mono a b ((a : Int) + 1) = -((b : Nat) : Rat) := by
  intro b; induction b with
  | zero => simp only [mono]; rw [if_neg (by omega)]; grind
  | succ b ih =>
    simp only [mono, W]
    rw [show (a : Int) + 1 - 1 = (a : Int) by omega, ih, mono_eq]
    simp only [Rat.natCast_add]; grind

theorem BSum_lt (L : List (Nat × Nat)) (k : Int) (h : ∀ ab, ab ∈ L → k < (ab.1 : Int)) :
    BSum L k = 0 := by
  induction L with
  | nil => rfl
  | cons ab L ih =>
    simp only [BSum, padd]
    rw [mono_lt ab.1 ab.2 k (h ab (by simp)), ih (fun c hc => h c (by simp [hc]))]; grind

theorem BSum_map_lt {β : Type} (L : List β) (m : Nat) (r : β → Nat) (k : Int) (hk : k < (m : Int)) :
    BSum (L.map (fun y => (m, r y))) k = 0 :=
  BSum_lt _ k (fun ab hab => by
    simp only [List.mem_map] at hab; obtain ⟨y, _, rfl⟩ := hab; exact hk)

theorem BSum_map_at {β : Type} (L : List β) (m : Nat) (r : β → Nat) :
    BSum (L.map (fun y => (m, r y))) (m : Int) = (L.length : Rat) := by
  induction L with
  | nil => show (0 : Rat) = ((0 : Nat) : Rat); grind
  | cons y L ih =>
    simp only [List.map, BSum, padd, List.length_cons]; rw [mono_eq, ih, Rat.natCast_add]; grind

theorem BSum_map_next {β : Type} (L : List β) (m : Nat) (r : β → Nat) :
    BSum (L.map (fun y => (m, r y))) ((m : Int) + 1) = -(L.map (fun y => ((r y : Nat) : Rat))).sum := by
  induction L with
  | nil => show (0 : Rat) = -(0 : Rat); grind
  | cons y L ih =>
    simp only [List.map, BSum, padd, List.sum_cons]; rw [mono_next, ih]; grind

/-- one step of the "lowest coefficient" argument -/
theorem BSum_low_step (L : List (Nat × Nat)) (k : Nat) (h : ∀ ab, ab ∈ L → k ≤ ab.1) :
    0 ≤ BSum L (k : Int) ∧ (BSum L (k : Int) = 0 → ∀ ab, ab ∈ L → k + 1 ≤ ab.1) := by
  induction L with
  | nil => exact ⟨by show (0 : Rat) ≤ 0; exact Rat.le_refl, fun _ ab hab => by simp at hab⟩
  | cons ab L ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun c hc => h c (by simp [hc]))
    have hab := h ab (by simp)
    have hm : mono ab.1 ab.2 (k : Int) = if ab.1 = k then 1 else 0 := by
      by_cases he : ab.1 = k
      · rw [if_pos he, ← he]; exact mono_eq _ _
      · rw [if_neg he]; exact mono_lt _ _ _ (by omega)
    simp only [BSum, padd]
    rw [hm]
    by_cases he : ab.1 = k
    · rw [if_pos he]; refine ⟨by grind, fun h0 => ?_⟩; exfalso; grind
    · rw [if_neg he]
      refine ⟨by grind, fun h0 => ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · omega
      · exact ih2 (by grind) c hc

theorem BSum_low_all (L : List (Nat × Nat)) : ∀ k : Nat,
    (∀ j : Nat, j < k → BSum L (j : Int) = 0) → ∀ ab, ab ∈ L → k ≤ ab.1 := by
  intro k; induction k with
  | zero => intro _ ab _; omega
  | succ k ih =>
    intro hz
    have hk := ih (fun j hj => hz j (by omega))
    exact (BSum_low_step L k hk).2 (hz k (by omega))

/-- a nonnegative Bernstein combination whose coefficients below `k` vanish has a nonnegative
`k`-th coefficient -/
theorem BSum_lowest_nonneg (L : List (Nat × Nat)) (k : Nat)
    (hz : ∀ j : Nat, j < k → BSum L (j : Int) = 0) : 0 ≤ BSum L (k : Int) :=
  (BSum_low_step L k (BSum_low_all L k hz)).1

/-! ### M2. total probability and the low coefficients of the chain polynomials -/

section Cor3
variable {α : Type} [DecidableEq α]

theorem padd_W_Z (p : Poly) : padd (W p) (Z p) = p := by
  funext k; simp only [padd, W, Z]; grind

/-- total probability: `Σ_{j ≤ M} P(T = j) = 1` once `M ≥ |x|` -/
theorem Cc_total : ∀ (x : List α) (s : Option α) (M : Nat), x.length ≤ M → Cc s M x = mono 0 0 := by
  intro x; induction x with
  | nil => intro s M _; exact Cc_nil s M
  | cons a x ih =>
    intro s M hM
    simp only [List.length_cons] at hM
    by_cases hs : s = some a
    · subst hs; rw [Cc_same]; exact ih _ _ (by omega)
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [Cc_diff s a x hs, Cm_succ, ih _ _ (by omega), ih _ _ (by omega)]
      exact padd_W_Z _

theorem g_lt (s : Option α) (m : Nat) (x : List α) (k : Int) (hk : k < (m : Int)) : g s m x k = 0 :=
  BSum_lt _ k (fun ab hab => by rw [WL_fst s m x ab hab]; exact hk)

theorem Cc_high (s : Option α) (x : List α) (m : Nat) : ∀ (d : Nat) (k : Int), k < (m : Int) + 2 →
    Cc s (m + 1 + d) x k = Cc s (m + 1) x k := by
  intro d; induction d with
  | zero => intro k _; rfl
  | succ d ih =>
    intro k hk
    show padd (Cc s (m + 1 + d) x) (g s (m + 1 + d + 1) x) k = _
    simp only [padd]; rw [ih k hk, g_lt s _ x k (by omega)]; grind

theorem g_none_eq (m : Nat) (x : List α) : g none m x = BSum ((Dt x m).map (fun y => (m, runs y))) := rfl

theorem natCast_lsum_runs (L : List (List α)) (t : Nat) :
    (((L.map (fun y => runs y + t)).sum : Nat) : Rat)
      = (L.map (fun y => ((runs y : Nat) : Rat))).sum + (t : Rat) * (L.length : Rat) := by
  induction L with
  | nil => show ((0 : Nat) : Rat) = 0 + (t : Rat) * ((0 : Nat) : Rat); grind
  | cons y L ih =>
    simp only [List.map, List.sum_cons, List.length_cons, Rat.natCast_add, ih]; grind

/-! ### M3. Corollary 3 -/

/-- Corollary 3 over `ℚ`: `(t+1)|D_{t+1}(x)| ≤ Σ_{y ∈ D_t(x)} r(y) + t |D_t(x)|`. -/
theorem corollary3_rat (x : List α) (t : Nat) (h1 : 1 ≤ t) :
    ((t + 1 : Nat) : Rat) * ((Dt x (t+1)).length : Rat)
      ≤ ((Dt x t).map (fun y => ((runs y : Nat) : Rat))).sum + (t : Rat) * ((Dt x t).length : Rat) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨q, hq, hK⟩ := K_PosZ x none (t'+1)
  have hKe := K_eq x none (t'+1)
  rw [hK, Cm_succ] at hKe
  obtain ⟨Lq, _, hqe⟩ := hq
  -- the coefficient identity at index j+1
  have hcoef : ∀ j : Nat, q (j : Int) = ((t'+1 : Nat) : Rat) * g none (t'+1) x ((j : Int) + 1)
      + ((j : Rat) + 1) * Cc none t' x ((j : Int) + 1) - (j : Rat) * Cc none t' x (j : Int) := by
    intro j
    have h := congrFun hKe ((j : Int) + 1)
    simp only [Z, padd, psmul, W, Dz] at h
    simp only [Int.add_sub_cancel, Int.sub_add_cancel] at h
    rw [h]
    have hj1 : (((j : Int) - 1 : Int) : Rat) + 1 = (j : Rat) := by push_cast; grind
    rw [hj1, Rat.intCast_natCast]
    grind
  -- low coefficients of g^{t} and g^{t+1}
  have gA_lt : ∀ i : Int, i < ((t'+1 : Nat) : Int) → g none (t'+1) x i = 0 := fun i hi => g_lt _ _ x i hi
  have gB_lt : ∀ i : Int, i < ((t'+1+1 : Nat) : Int) → g none (t'+1+1) x i = 0 := fun i hi => g_lt _ _ x i hi
  have gA_at : g none (t'+1) x ((t'+1 : Nat) : Int) = ((Dt x (t'+1)).length : Rat) := by
    rw [g_none_eq]; exact BSum_map_at _ _ _
  have gA_next : g none (t'+1) x (((t'+1 : Nat) : Int) + 1)
      = -((Dt x (t'+1)).map (fun y => ((runs y : Nat) : Rat))).sum := by
    rw [g_none_eq]; exact BSum_map_next _ _ _
  have gB_at : g none (t'+1+1) x ((t'+1+1 : Nat) : Int) = ((Dt x (t'+1+1)).length : Rat) := by
    rw [g_none_eq]; exact BSum_map_at _ _ _
  -- total probability: C^{t-1}(i) = -g^t(i) - g^{t+1}(i) for 1 ≤ i ≤ t+1
  have hc : ∀ i : Int, 1 ≤ i → i ≤ (t' : Int) + 2 →
      Cc none t' x i = -(g none (t'+1) x i) - g none (t'+1+1) x i := by
    intro i hi1 hi2
    have hh := Cc_high none x (t'+1) x.length i (by omega)
    rw [Cc_total x none _ (by omega)] at hh
    have h0 : mono 0 0 i = 0 := by simp only [mono]; rw [if_neg (by omega)]
    rw [h0] at hh
    have hdef : Cc none (t'+1+1) x i = Cc none t' x i + g none (t'+1) x i + g none (t'+1+1) x i := rfl
    rw [hdef] at hh
    grind
  -- all coefficients of q below t vanish
  have hz : ∀ j : Nat, j < t' + 1 → BSum Lq (j : Int) = 0 := by
    intro j hj
    rw [← hqe, hcoef j]
    have e1 : g none (t'+1+1) x ((j : Int) + 1) = 0 := gB_lt _ (by omega)
    have e2 := hc ((j : Int) + 1) (by omega) (by omega)
    rw [e2, e1]
    by_cases hj0 : j = 0
    · subst hj0
      by_cases ht : t' = 0
      · subst ht; push_cast; grind
      · rw [gA_lt _ (by omega)]; grind
    · have e3 := hc (j : Int) (by omega) (by omega)
      rw [e3, gA_lt (j : Int) (by omega), gB_lt (j : Int) (by omega)]
      by_cases hjt : j = t'
      · subst hjt; push_cast; grind
      · rw [gA_lt _ (by omega)]; grind
  have hpos := BSum_lowest_nonneg Lq (t'+1) hz
  rw [← hqe, hcoef (t'+1)] at hpos
  have eI : ((t'+1 : Nat) : Int) + 1 = ((t'+1+1 : Nat) : Int) := by omega
  have gA_next' : g none (t'+1) x ((t'+1+1 : Nat) : Int)
      = -((Dt x (t'+1)).map (fun y => ((runs y : Nat) : Rat))).sum := by rw [← eI]; exact gA_next
  rw [eI] at hpos
  rw [hc ((t'+1+1 : Nat) : Int) (by omega) (by omega), hc ((t'+1 : Nat) : Int) (by omega) (by omega),
    gA_next', gA_at, gB_at, gB_lt ((t'+1 : Nat) : Int) (by omega)] at hpos
  push_cast at hpos ⊢
  grind

/-- **Corollary 3 (local deletion-ball inequality).** For every word `x` over any alphabet with decidable
equality and every `t ≥ 1`: `(t+1) · |D_{t+1}(x)| ≤ Σ_{y ∈ D_t(x)} (r(y) + t)`, where `Dt x t` is the
duplicate-free enumeration of the length-`(|x|-t)` subsequences of `x` (`Dt_mem`, `Dt_nodup`). -/
theorem corollary3 (x : List α) (t : Nat) (h1 : 1 ≤ t) :
    (t + 1) * (Dt x (t+1)).length ≤ ((Dt x t).map (fun y => runs y + t)).sum := by
  have h := corollary3_rat x t h1
  rw [← natCast_lsum_runs, ← Rat.natCast_mul] at h
  exact Rat.natCast_le_natCast.mp h

end Cor3

/-! ### M4. sanity checks (kernel `decide`) -/

example : (Dt [0, 0, 1, 1, 0] 1).length = 3 := by decide
example : (2 : Nat) * (Dt [0, 0, 1, 1, 0] 2).length ≤ ((Dt [0, 0, 1, 1, 0] 1).map (fun y => runs y + 1)).sum := by decide

end CF

#print axioms CF.corollary3

/-! ############################################################################################
  ## N. Track 7 addendum (2026-11-28): Corollary 3 for every `t ≥ 0`, and the exact finite-length
  ##    list-decoding converse.  Pure Lean 4 core (v4.33.1): no Mathlib, no `sorry`,
  ##    no `native_decide`, no `bv_decide`, no `axiom`.  Nothing above this line was changed.
  ############################################################################################ -/

namespace CF

/-! ### N1. Corollary 3 at `t = 0`: `|D_1(x)| ≤ r(x)` -/

section Cor3All
variable {α : Type} [DecidableEq α]

/-- exactly one canonical output keeps every letter -/
theorem WL_len_zero : ∀ (x : List α) (s : Option α), (WL s 0 x).length = 1 := by
  intro x; induction x with
  | nil => intro s; rw [WL_nil]; rfl
  | cons a x ih =>
    intro s
    by_cases hs : s = some a
    · subst hs; rw [WL_same]; exact ih _
    · rw [WL_diff s a 0 x hs]; simp only [List.append_nil, List.length_map]; exact ih _

/-- at most `runsFrom s x` canonical outputs have exactly one deletion -/
theorem WL_len_one : ∀ (x : List α) (s : Option α), (WL s 1 x).length ≤ runsFrom s x := by
  intro x; induction x with
  | nil => intro s; rw [WL_nil]; simp [runsFrom]
  | cons a x ih =>
    intro s
    by_cases hs : s = some a
    · subst hs; rw [WL_same]; simp only [runsFrom]; have := ih (some a); omega
    · rw [WL_diff s a 1 x hs]
      simp only [List.length_append, List.length_map, runsFrom, if_neg hs]
      have h1 := ih (some a); have h2 := WL_len_zero x s; omega

theorem Dt_zero (x : List α) : Dt x 0 = [x] := by
  have hl : (Dt x 0).length = 1 := by
    have h := WL_len_zero x none
    simp only [WL, List.length_map] at h
    exact h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
  have hx : x ∈ Dt x 0 := (Dt_mem x 0 x).mpr ⟨List.Sublist.refl x, rfl⟩
  rw [ha] at hx ⊢
  simp only [List.mem_singleton] at hx
  rw [hx]

theorem Dt_one_length (x : List α) : (Dt x 1).length ≤ runs x := by
  have h := WL_len_one x none
  simp only [WL, List.length_map] at h
  exact h

/-- Corollary 3 at `t = 0`: `1 · |D_1(x)| ≤ Σ_{y ∈ D_0(x)} (r(y) + 0) = r(x)`. -/
theorem corollary3_zero (x : List α) :
    1 * (Dt x 1).length ≤ ((Dt x 0).map (fun y => runs y + 0)).sum := by
  rw [Dt_zero]
  simp only [List.map, List.sum_cons, List.sum_nil]
  have := Dt_one_length x
  omega

/-- **Corollary 3 for every `t ≥ 0`** (no length hypothesis): for every word `x` over any alphabet
with decidable equality, `(t+1) · |D_{t+1}(x)| ≤ Σ_{y ∈ D_t(x)} (r(y) + t)`.  The case `t = 0` reads
`|D_1(x)| ≤ r(x)`; the cases `t ≥ 1` are `corollary3`. -/
theorem corollary3_all (x : List α) (t : Nat) :
    (t + 1) * (Dt x (t+1)).length ≤ ((Dt x t).map (fun y => runs y + t)).sum := by
  cases t with
  | zero => exact corollary3_zero x
  | succ t => exact corollary3 x (t+1) (by omega)

end Cor3All

/-! ### N2. double counting for list-decodable codes -/

theorem lsum_add2 {β : Type} (l : List β) (f g : β → Rat) :
    (l.map (fun b => f b + g b)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons a l ih => simp only [List.map, List.sum_cons, ih]; grind

theorem lsum_swap {β γ : Type} (l1 : List β) (l2 : List γ) (f : β → γ → Rat) :
    (l1.map (fun a => (l2.map (fun b => f a b)).sum)).sum
      = (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [lsum_const]; grind
  | cons a l1 ih =>
    rw [List.map_cons, List.sum_cons, ih, ← lsum_add2]
    congr 1

theorem lsum_filter_ite {β : Type} (l : List β) (p : β → Bool) (w : β → Rat) :
    ((l.filter p).map w).sum = (l.map (fun y => if p y then w y else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]; simp only [List.map, List.sum_cons, ih, hp, if_true]
    · rw [List.filter_cons_of_neg hp]; simp only [List.map, List.sum_cons, ih]
      simp only [hp]; grind

theorem lsum_ite_count {β : Type} (l : List β) (p : β → Bool) (c : Rat) :
    (l.map (fun x => if p x then c else 0)).sum = ((l.filter p).length : Rat) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]
      simp only [List.map, List.sum_cons, ih, hp, if_true, List.length_cons, Rat.natCast_add]; grind
    · rw [List.filter_cons_of_neg hp]; simp only [List.map, List.sum_cons, ih]
      simp only [hp]; grind

theorem lsum_le {β : Type} (l : List β) (f g : β → Rat) (h : ∀ y, y ∈ l → f y ≤ g y) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    simp only [List.map, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    grind

/-- **Weak LP duality for list decoding.**  If `C` is a list of words of length `n` over `Fin q`
and every word `y` of length `n - t` is a subsequence of at most `L` members of `C`, then
`|C| ≤ L · Σ_{y ∈ [q]^{n-t}} 1/C(r(y)+t-1, t)`. -/
theorem list_code_bound (q n t L : Nat) (h1 : 1 ≤ t) (h2 : t < n) (C : List (List (Fin q)))
    (hlen : ∀ x, x ∈ C → x.length = n)
    (hlist : ∀ y : List (Fin q), y.length + t = n →
      (C.filter (fun x => decide (y.Sublist x))).length ≤ L) :
    (C.length : Rat) ≤ (L : Rat) * ((allWords q (n - t)).map (wt t)).sum := by
  -- each codeword contributes at least 1 (Theorem 1)
  have hcount : (C.length : Rat) ≤ (C.map (fun x => ((Dt x t).map (wt t)).sum)).sum := by
    clear hlist
    induction C with
    | nil => simp
    | cons a C ih =>
      have ha := main_canon a t h1 (by rw [hlen a (by simp)]; exact h2)
      have := ih (fun x hx => hlen x (by simp [hx]))
      simp only [List.length_cons, List.map, List.sum_cons, Rat.natCast_add]
      grind
  -- rewrite each row over all of `[q]^{n-t}`
  have hrow : ∀ x, x ∈ C → ((Dt x t).map (wt t)).sum
      = (((allWords q (n - t)).filter (fun y => decide (y.Sublist x))).map (wt t)).sum := by
    intro x hx
    apply perm_sum_wt
    rw [List.perm_ext_iff_of_nodup (Dt_nodup x t) (List.Pairwise.filter _ (nodup_allWords q (n - t)))]
    intro y
    rw [Dt_mem, List.mem_filter, mem_allWords, hlen x hx, decide_eq_true_eq]
    constructor
    · intro hy; exact ⟨by omega, hy.1⟩
    · intro hy; exact ⟨hy.2, by omega⟩
  have hsum1 : (C.map (fun x => ((Dt x t).map (wt t)).sum)).sum
      = (C.map (fun x => ((allWords q (n - t)).map
          (fun y => if decide (y.Sublist x) then wt t y else 0)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro x hx; rw [hrow x hx, lsum_filter_ite]
  rw [hsum1, lsum_swap] at hcount
  -- each column is at most `L · w(y)`
  have hcol : ∀ y, y ∈ allWords q (n - t) →
      (C.map (fun x => if decide (y.Sublist x) then wt t y else 0)).sum ≤ (L : Rat) * wt t y := by
    intro y hy
    rw [lsum_ite_count C (fun x => decide (y.Sublist x)) (wt t y)]
    have hy' : y.length + t = n := by rw [mem_allWords] at hy; omega
    have hcR : (((C.filter (fun x => decide (y.Sublist x))).length : Nat) : Rat) ≤ (L : Rat) :=
      Rat.natCast_le_natCast.mpr (hlist y hy')
    have hw := wt_nonneg t y
    have := Rat.mul_le_mul_of_nonneg_left hcR hw
    grind
  have hle := lsum_le _ _ _ hcol
  rw [← list_sum_smul] at hle
  exact Rat.le_trans hcount hle

end CF

/-! ### N3. the integer list-decoding converse -/

/-- `C` is a `q`-ary `(t, L)`-list-decodable deletion code of length `n`: a duplicate-free list of
words of length `n` over `Fin q` such that every word `y` of length `n - t` lies in `D_t(x)` (i.e. is a
subsequence of `x`) for at most `L` codewords `x ∈ C`. -/
def IsListDecodableDeletionCode (q n t L : Nat) (C : List (List (Fin q))) : Prop :=
  C.Nodup ∧ (∀ x, x ∈ C → x.length = n) ∧
  (∀ y : List (Fin q), y.length + t = n → (C.filter (fun x => decide (y.Sublist x))).length ≤ L)

/-- **Exact finite-length list-decoding converse** (all `q ≥ 2`, `t ≥ 1`, `n > t`, `L ≥ 0`):
`(q-1)^t C(n-1,t) |C| ≤ L · (q^n - q Σ_{j<t} (q-1)^j C(n-1,j))`. -/
theorem list_decodable_deletion_bound
    (q n t L : Nat) (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    (C : List (List (Fin q))) (hC : IsListDecodableDeletionCode q n t L C) :
    (q - 1) ^ t * Nat.choose (n - 1) t * C.length ≤
      L * (q ^ n - q * (List.range t).foldl (fun acc j => acc + (q - 1) ^ j * Nat.choose (n - 1) j) 0) := by
  -- note: `hq` is not needed (for q ≤ 1 the left side is 0); it is kept to match the stated theorem
  have _hq1 : 1 ≤ q := Nat.le_of_succ_le hq
  obtain ⟨_hnd, hlen, hlist⟩ := hC
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 + t := ⟨n - t - 1, by omega⟩
  have hcb := CF.list_code_bound q (M + 1 + t) t L ht hnt C hlen hlist
  have e2 : M + 1 + t - t = M + 1 := by omega
  rw [e2] at hcb
  have hs := CF.sum_wt_allWords q t M
  have hb := CF.binom_split q t M
  have hf := CF.foldl_eq_fsum (fun j => (q - 1) ^ j * Nat.choose (M + t) j) t
  have e1 : M + 1 + t - 1 = M + t := by omega
  rw [e1]
  have hK : (0 : Rat) ≤ ((((q - 1) ^ t * Nat.choose (M + t) t : Nat)) : Rat) := Rat.natCast_nonneg
  have hmul := Rat.mul_le_mul_of_nonneg_left hcb hK
  have hLs := congrArg (fun z => (L : Rat) * z) hs
  have hLb := congrArg (fun z => (L : Rat) * z) hb
  generalize (List.range t).foldl (fun acc j => acc + (q - 1) ^ j * Nat.choose (M + t) j) 0 = F at *
  generalize (q - 1) ^ t * Nat.choose (M + t) t = K at *
  have key : ((K * C.length + L * (q * F) : Nat) : Rat) ≤ ((L * q ^ (M + 1 + t) : Nat) : Rat) := by
    simp only [Rat.natCast_add, Rat.natCast_mul]
    rw [hf]
    grind
  have key' : K * C.length + L * (q * F) ≤ L * q ^ (M + 1 + t) := Rat.natCast_le_natCast.mp key
  rw [Nat.mul_sub]
  omega

/-- **Clean binomial list-decoding converse**: `(q-1)^t C(n-1,t) |C| ≤ L q^n`.  Taking logarithms and
Stirling's formula gives `(1/n) log_q |C| ≤ (1/n) log_q L + 1 - H_q(t/n) + o(1)`. -/
theorem list_decodable_binomial_bound
    (q n t L : Nat) (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    (C : List (List (Fin q))) (hC : IsListDecodableDeletionCode q n t L C) :
    (q - 1) ^ t * Nat.choose (n - 1) t * C.length ≤ L * q ^ n :=
  Nat.le_trans (list_decodable_deletion_bound q n t L hq ht hnt C hC)
    (Nat.mul_le_mul_left L (Nat.sub_le _ _))

/-- a `t`-deletion-correcting code is `(t, 1)`-list-decodable -/
theorem IsQaryDeletionCode.listDecodable_one {q n t : Nat} {C : List (List (Fin q))}
    (hC : IsQaryDeletionCode q n t C) : IsListDecodableDeletionCode q n t 1 C := by
  obtain ⟨hnd, hlen, hdisj⟩ := hC
  refine ⟨hnd, hlen, fun y hy => ?_⟩
  have hnd' : (C.filter (fun x => decide (y.Sublist x))).Nodup := List.Pairwise.filter _ hnd
  have hmem : ∀ a, a ∈ C.filter (fun x => decide (y.Sublist x)) → a ∈ C ∧ y.Sublist a := by
    intro a ha; rw [List.mem_filter] at ha; exact ⟨ha.1, of_decide_eq_true ha.2⟩
  generalize C.filter (fun x => decide (y.Sublist x)) = F at hnd' hmem
  match F, hnd', hmem with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: rest, hnd', hmem =>
    exfalso
    have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd').1 (by simp [h])
    exact hdisj a ha.1 b hb.1 hab y hy ha.2 hb.2

/-- consistency check: `L = 1` in `list_decodable_deletion_bound` recovers `closed_form_deletion_bound` -/
theorem closed_form_deletion_bound_via_list
    (q n t : Nat) (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    (C : List (List (Fin q))) (hC : IsQaryDeletionCode q n t C) :
    (q - 1) ^ t * Nat.choose (n - 1) t * C.length ≤
      q ^ n - q * (List.range t).foldl (fun acc j => acc + (q - 1) ^ j * Nat.choose (n - 1) j) 0 := by
  have h := list_decodable_deletion_bound q n t 1 hq ht hnt C hC.listDecodable_one
  rw [Nat.one_mul] at h
  exact h

/-! ### N4. sanity checks (kernel `decide`) -/

example : (CF.Dt [0, 0, 1, 1, 0] 1).length = CF.runs [0, 0, 1, 1, 0] := by decide
example : CF.Dt [0, 1, 1] 0 = [[0, 1, 1]] := by decide
example : (([[0, 0], [0, 1], [1, 1]] : List (List (Fin 2))).filter
    (fun x => decide (([0] : List (Fin 2)).Sublist x))).length = 2 := by decide

#print axioms CF.corollary3_all
#print axioms list_decodable_deletion_bound
#print axioms list_decodable_binomial_bound
#print axioms IsQaryDeletionCode.listDecodable_one
#print axioms closed_form_deletion_bound_via_list
