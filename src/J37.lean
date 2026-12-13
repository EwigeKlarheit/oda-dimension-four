import J36

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L

variable {v w : V} {p q : I} (hm : T.card=3) (E : Ends S i T v w p q)
include hm E


def bump (S : Smooth V I) (i j : I) (t : ℤ) : ℤ := by
  classical
  exact if t=2 ∧ ¬S.climb i (fun k => k=j) then 1 else 0

omit [Fintype I] L hm E in
theorem bump_bound {t : ℤ} (i j : I) : 0 ≤ bump S i j t ∧ bump S i j t ≤ 1 := by
  unfold bump;split <;> omega

omit [Fintype I] L hm E in
theorem bump_le {d : L4} (hd : Site V 1 d) (ht : 2 ≤ S.sl i d) (j : I) :
    bump S i j 2 ≤ S.sl j d := by
  have := (S.sl_iff _).mp hd j
  unfold bump;split
  · rename_i h
    have he : S.sl j d ≠ 0 := fun e => h.2 ⟨d,hd,ht,by rintro k rfl;exact e⟩
    omega
  exact this

theorem width_two (hd : ∀ j, 3 ≤ S.D z j) {x : L4} (hx : S.sl i x = 2)
    (hl : ∀ j ∈ T, 1 ≤ S.sl j x) :
    bump S i p 2 + bump S i q 2 ≤ S.sl p x + S.sl q x := by
  obtain ⟨u,hu,ht⟩ := S.base_top i (S.row p+S.row q)
  rcases le_or_gt (S.speed u (S.row p+S.row q) i) 0 with ha|ha
  · obtain ⟨d,h₀,h₁,he⟩ := S.climb_chart hu (S.reach hd _)
    refine (add_le_add (bump_le h₀ h₁ p) (bump_le h₀ h₁ q)).trans (L.charge hm E hu ht x d
      (mul_le_mul_of_nonpos_left (hx.trans_le h₁) ha) ?_)
    intro j hj hh
    exact (he j (by rintro rfl;exact L.omitRow hj) hh).1.trans (hl _ hj)
  let y := u.val + S.step u i
  have hh := L.charge hm E hu ht x y (by
    unfold y;rw [hx,S.sl_add,S.coeff_unit hu,show S.sl i u = 0 from hu];omega) (by
      intro j hj h
      have hn : j ≠ i := by rintro rfl;exact L.omitRow hj
      unfold y;rw [S.sl_add,S.coeff_zero h hn,show S.sl j u =0 from h]
      have := hl _ hj;omega)
  have hh' := L.no_ties hm E u hu
  have := bump_bound (S:=S) (t:=2) i p
  have := bump_bound (S:=S) (t:=2) i q
  unfold y at hh;rw [S.sl_add,S.sl_add] at hh
  unfold speed at ha;rw [AddMonoidHom.add_apply] at ha
  unfold level at hh';unfold sl at hh ⊢;omega

end Label

end Oda.Concrete.Smooth

