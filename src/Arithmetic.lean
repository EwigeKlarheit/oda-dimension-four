import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace OdaXII
set_option autoImplicit false

/-- Natural Euclidean division gives nonnegative coefficients for adjacent
positive integers as soon as the target is at least the square of the larger. -/
theorem adjacentMultiples (b n : ℕ) (hb : 2 ≤ b) (hn : b * b ≤ n) :
    ∃ x y : ℕ, n = x * (b - 1) + y * b := by
  let q := n / (b - 1)
  let r := n % (b - 1)
  have hpos : 0 < b - 1 := by omega
  have hr : r < b - 1 := Nat.mod_lt _ hpos
  have hdiv : q * (b - 1) + r = n := by
    dsimp [q, r]
    simpa [Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div n (b - 1))
  have hq : r ≤ q := by
    by_contra h
    have hq' : q + 1 ≤ b := by omega
    have hp : (q + 1) * (b - 1) ≤ b * (b - 1) := Nat.mul_le_mul_right _ hq'
    have hb' : b * (b - 1) ≤ b * b := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    rw [Nat.add_mul, one_mul] at hp
    omega
  have hb' : (b - 1) + 1 = b := by omega
  refine ⟨q - r, r, ?_⟩
  calc
    n = q * (b - 1) + r := hdiv.symm
    _ = ((q - r) + r) * (b - 1) + r := by rw [Nat.sub_add_cancel hq]
    _ = (q - r) * (b - 1) + r * b := by
      have hmul : r * b = r * (b - 1) + r := calc
        r * b = r * ((b - 1) + 1) := congrArg (r * ·) hb'.symm
        _ = _ := by simp [Nat.mul_add]
      rw [Nat.add_mul, Nat.add_assoc, hmul]

/-- A single target is a member once two adjacent multiples are members and
the additive submonoid is closed under taking integral halves. -/
theorem dyadic_descent {G : Type*} [AddCommMonoid G] (S : AddSubmonoid G)
    (half : ∀ x : G, (2 : ℕ) • x ∈ S → x ∈ S)
    (x : G) (b : ℕ) (hb : 2 ≤ b)
    (hbig : b • x ∈ S) (hsmall : (b - 1) • x ∈ S) : x ∈ S := by
  have down : ∀ k : ℕ, (2 ^ k : ℕ) • x ∈ S → x ∈ S := by
    intro k
    induction k with
    | zero =>
      intro hz
      simpa only [pow_zero, one_nsmul] using hz
    | succ k ih =>
      intro hk
      apply ih
      apply half
      rw [← mul_nsmul, ← pow_succ]
      exact hk
  let k := b * b
  have hk : k ≤ (2 : ℕ) ^ k := by
    induction k with
    | zero => decide
    | succ n ihn =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ)^n := by positivity
      omega
  obtain ⟨u, v, h⟩ := adjacentMultiples b (2 ^ k) hb hk
  apply down k
  rw [h, add_nsmul, mul_comm u (b - 1), mul_comm v b, mul_nsmul, mul_nsmul]
  exact S.add_mem (S.nsmul_mem hsmall u) (S.nsmul_mem hbig v)

theorem integerResidualChoice (s t count : ℕ) (hs : s + t = count)
    (hn : count ≤ 5) : s ≤ 2 ∨ t ≤ 2 := by omega

end OdaXII

#print axioms OdaXII.adjacentMultiples
#print axioms OdaXII.dyadic_descent
#print axioms OdaXII.integerResidualChoice
