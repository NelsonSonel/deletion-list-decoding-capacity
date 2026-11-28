import ClosedFormFull

namespace RedTeam

/-- Remove one position, either the head or a position strictly to its right. -/
inductive One {α : Type} : List α → List α → Prop where
  | head (a : α) (x : List α) : One (a :: x) x
  | tail (a : α) : One x y → One (a :: x) (a :: y)

/-- Exactly k successive operations, with the intermediate words as witnesses. -/
inductive Steps {α : Type} : Nat → List α → List α → Prop where
  | stop (x : List α) : Steps 0 x x
  | next : One x z → Steps k z y → Steps (k+1) x y

theorem One.spec {x y : List α} (h : One x y) :
    y.Sublist x ∧ y.length + 1 = x.length := by
  induction h with
  | head a x => exact ⟨.cons a (.refl x), rfl⟩
  | tail a h ih => exact ⟨.cons_cons a ih.1, by simp only [List.length_cons]; omega⟩

theorem Steps.keep (a : α) {x y : List α} (h : Steps k x y) :
    Steps k (a :: x) (a :: y) := by
  induction h with
  | stop => exact .stop _
  | next one _ ih => exact .next (.tail a one) ih

theorem steps_iff {x y : List α} {k : Nat} :
    Steps k x y ↔ y.Sublist x ∧ y.length + k = x.length := by
  constructor
  · intro path
    induction path with
    | stop => exact ⟨.refl _, by omega⟩
    | next one _ ih =>
      obtain ⟨sub, len⟩ := one.spec
      exact ⟨ih.1.trans sub, by omega⟩
  · rintro ⟨sub, len⟩
    induction sub generalizing k with
    | slnil => have : k = 0 := by simpa using len
               subst k; exact .stop _
    | cons a sub ih =>
      have := sub.length_le
      simp only [List.length_cons] at len
      cases k with
      | zero => omega
      | succ k => exact .next (.head a _) (ih (by omega))
    | cons_cons a sub ih =>
      simp only [List.length_cons] at len
      exact (ih (by omega)).keep a

theorem ball_iff [DecidableEq α] {x y : List α} :
    y ∈ CF.Dt x k ↔ Steps k x y := (CF.Dt_mem ..).trans steps_iff.symm

/-- Every collection of distinct candidates that can actually generate a given
    received word has size at most L. The received word has no length premise. -/
def Operational (q n t L : Nat) (C : List (List (Fin q))) : Prop :=
  C.Nodup ∧ (∀ x ∈ C, x.length = n) ∧
  ∀ (y : List (Fin q)) (S : List (List (Fin q))), S.Nodup →
    (∀ x ∈ S, x ∈ C ∧ Steps t x y) → S.length ≤ L

theorem code_iff (q n t L : Nat) (C : List (List (Fin q))) :
    Operational q n t L C ↔ IsListDecodableDeletionCode q n t L C := by
  constructor
  · rintro ⟨nd, len, cap⟩
    refine ⟨nd, len, fun y hy => cap y _ (.filter _ nd) ?_⟩
    intro x hx
    obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
    exact ⟨hx, steps_iff.mpr ⟨of_decide_eq_true hs, hy.trans (len x hx).symm⟩⟩
  · rintro ⟨nd, len, cap⟩
    refine ⟨nd, len, fun y S hS candidates => ?_⟩
    cases S with
    | nil => exact Nat.zero_le _
    | cons a S =>
      obtain ⟨ha, path⟩ := candidates a (by simp)
      have hy := (steps_iff.mp path).2.trans (len a ha)
      apply Nat.le_trans (hS.length_le_of_subset ?_) (cap y hy)
      intro x hx
      obtain ⟨hc, hp⟩ := candidates x hx
      exact List.mem_filter.mpr ⟨hc, decide_eq_true (steps_iff.mp hp).1⟩

/-- The exact-radius specification bounds every list obtained with at most t
    deletions. A common prefix of the received word gives a common exact output. -/
theorem up_to {q n t L : Nat} (ht : t ≤ n) {C : List (List (Fin q))}
    (hC : Operational q n t L C) (y : List (Fin q)) (S : List (List (Fin q)))
    (nd : S.Nodup) (candidates : ∀ x ∈ S, x ∈ C ∧ ∃ k ≤ t, Steps k x y) :
    S.length ≤ L := by
  apply hC.2.2 (y.take (n-t)) S nd
  intro x hx
  obtain ⟨hc, k, hk, path⟩ := candidates x hx
  obtain ⟨sub, len⟩ := steps_iff.mp path
  have length_n := hC.2.1 x hc
  exact ⟨hc, steps_iff.mpr ⟨(List.take_sublist ..).trans sub, by
    rw [List.length_take]; omega⟩⟩

/-- The second ball in the KK reciprocal sum is empty if its input is too short. -/
theorem too_many_deletions [DecidableEq α] {x : List α} (hk : x.length < k) :
    CF.Dt x k = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  have len := ((CF.Dt_mem ..).mp hy).2
  omega

theorem headline {q n t L : Nat} (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    {C : List (List (Fin q))} (h : Operational q n t L C) :
    (q - 1)^t * Nat.choose (n-1) t * C.length ≤
      L * (q^n - q * (List.range t).foldl (fun s j => s + (q-1)^j * Nat.choose (n-1) j) 0) :=
  list_decodable_deletion_bound q n t L hq ht hnt C ((code_iff ..).mp h)

/-- A second derivation of the rational quotient, from the weighted list bound
    and the exact value of the weight sum. All subtraction here is rational. -/
theorem headline_rational {q n t L : Nat} (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    {C : List (List (Fin q))} (h : Operational q n t L C) :
    (C.length : Rat) ≤ (L : Rat) *
      ((((q^n : Nat) : Rat) - (q : Rat) *
        (((List.range t).foldl (fun s j => s + (q-1)^j * Nat.choose (n-1) j) 0 : Nat) : Rat)) /
        (((q-1)^t * Nat.choose (n-1) t : Nat) : Rat)) := by
  have code := (code_iff ..).mp h
  have cover := CF.list_code_bound q n t L ht hnt C code.2.1 code.2.2
  have weight := CF.kk_closed_form_sum q n t hq ht hnt (CF.allWords q (n-t))
    (CF.nodup_allWords ..) (CF.mem_allWords q (n-t))
  have weight_fn : (CF.wt t : List (Fin q) → Rat) =
      fun y => 1 / ((Nat.choose (CF.runs y + t - 1) t : Nat) : Rat) := by
    funext y
    simp only [CF.wt, CF.choose_eq_nat]
  rw [weight_fn, weight] at cover
  rw [CF.foldl_eq_fsum]
  exact cover

theorem zero_list {q n t : Nat} (hq : 2 ≤ q) (ht : 1 ≤ t) (hnt : t < n)
    {C : List (List (Fin q))} (h : Operational q n t 0 C) : C = [] := by
  have H := headline hq ht hnt h
  have pos := Nat.mul_pos (Nat.pow_pos (a := q-1) (by omega) (n := t))
    (CF.nchoose_pos (n-1) t (by omega))
  rw [Nat.zero_mul] at H
  apply Classical.byContradiction
  intro hc
  have size : 0 < C.length := Nat.pos_of_ne_zero (fun hz => hc (List.length_eq_zero_iff.mp hz))
  exact Nat.not_lt_of_ge H (Nat.mul_pos pos size)

/- The rational upper bound here is 24/5. Four distinct words attain its
   integer part, and an output actually has list size two. -/
def witness : List (List (Fin 2)) :=
  [[0,0,0,0,0,0], [1,1,1,1,1,1], [0,0,0,0,0,1], [1,1,1,1,1,0]]

theorem witness_ok : Operational 2 6 4 2 witness := by
  apply (code_iff ..).mpr
  refine ⟨by decide, ?_, ?_⟩
  · intro x hx
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  · have all : ∀ y ∈ CF.allWords 2 2,
        (witness.filter (fun x => decide (y.Sublist x))).length ≤ 2 := by decide
    intro y hy
    exact all y ((CF.mem_allWords ..).mpr (by omega))

theorem witness_requires_two : ¬ Operational 2 6 4 1 witness := by
  intro h
  have cap := ((code_iff ..).mp h).2.2 [0,0] (by decide)
  change 2 ≤ 1 at cap
  omega

theorem witness_optimal {C : List (List (Fin 2))} (h : Operational 2 6 4 2 C) :
    C.length ≤ witness.length := by
  have H := headline (by decide) (by decide) (by decide) h
  change 5 * C.length ≤ 24 at H
  change C.length ≤ 4
  omega

theorem witness_floor :
    witness.length = (2 * (2^6 - 2 * (List.range 4).foldl
      (fun s j => s + (2-1)^j * Nat.choose (6-1) j) 0)) /
      ((2-1)^4 * Nat.choose (6-1) 4) := by decide

end RedTeam

#print axioms RedTeam.steps_iff
#print axioms RedTeam.ball_iff
#print axioms RedTeam.code_iff
#print axioms RedTeam.up_to
#print axioms RedTeam.too_many_deletions
#print axioms RedTeam.headline
#print axioms RedTeam.headline_rational
#print axioms RedTeam.zero_list
#print axioms RedTeam.witness_ok
#print axioms RedTeam.witness_requires_two
#print axioms RedTeam.witness_optimal
#print axioms RedTeam.witness_floor
