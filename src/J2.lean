import J1

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

structure Trace (S : Smooth V I) (z : L4) (p : L4 →+ ℤ) (a : I → ℤ) (u : I → ℝ) (s : ℤ) : Prop where
  cost : ∑ i, S.D z i * a i = s
  vertex : ∃ v : V, a = S.speed v p ∧ ∀ i, S.level i v ≠ 0 → u i = 0

namespace Trace
variable {s t : ℤ} (A : S.Trace z p a u s)

include A in
theorem relations (B : S.Trace z p b v t) (ht : t-s = 2) :
    (∀ d : L4, ∑ j, (b j-a j) * (S.height j - S.row j d) = 1) ∧
      ∑ j, S.D z j * (b j-a j) = 2 := by
  have e : ∑ j, S.D z j * (b j-a j) = 2 := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,A.cost,B.cost,ht]
  refine ⟨?_,e⟩
  obtain ⟨q,hq,_⟩ := A.vertex
  obtain ⟨r,hr,_⟩ := B.vertex
  intro d
  simp_rw [sub_mul,Finset.sum_sub_distrib,hq,hr]
  have eq := S.speed_level q p z d;have er := S.speed_level r p z d
  have ha := A.cost;have hb := B.cost
  rw [hq] at ha;rw [hr] at hb;omega

include A in
theorem reverse_side : S.Trace z (-p) (fun i => -a i) u (-s) := by
  obtain ⟨v,hv,hm⟩ := A.vertex
  refine ⟨?_,v,?_,hm⟩
  · simp only [mul_neg,Finset.sum_neg_distrib,A.cost]
  rw [hv];funext i;simp [speed]

include A in
theorem forbid (B : S.Trace z p b v t) (ht : t-s = 2) (hn : ¬S.correction z)
    {i : I} (h : S.D z i ≤ 4) (hi : b i ≤ a i - 2)
    (hj : ∀ j, j ≠ i → a j ≤ b j) : False :=
  hn ⟨i,a i-b i,fun j => b j-a j,h,by omega,by simp,fun j ne => sub_nonneg.mpr (hj j ne),
    A.relations B ht⟩

end Trace

end Oda.Concrete.Smooth

