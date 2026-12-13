import J18

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

theorem shallow (S : Smooth V I) (hd : ∀ i, 3 ≤ S.D z i) {p : L4 →+ ℤ}
    (hp : p ≠ 0) (hb : ∀ v : V, 2*p v - p z ≤ 5) :
    ∃ j, S.row j = p ∧ S.D z j ≤ 5 := by
  classical
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  obtain ⟨v,hv⟩ := width_at (Y (V := V) 0) (extend p)
  let a := S.speed v p
  have hm (i) : 0 ≤ a i := by
    have hi := coord_nonneg (S.chart 0) hv.symm i
    change 0 ≤ -extend p (embed (S.step v i)) at hi
    rw [← S.speed_eval] at hi
    exact_mod_cast hi
  have hh : pos (S.D z) a ≤ 5 := by
    simp only [pos,max_eq_left (hm _)]
    exact (S.speed_price v p z).trans_le (hb v)
  rcases Tariff.pos_cases (a:=a) hd with ⟨he,_⟩|⟨i,hi,ht⟩
  · apply False.elim;apply hp
    apply AddMonoidHom.ext; intro d
    rw [S.speed_real v p d]
    have ha (j) : S.speed v p j = 0 := le_antisymm (he j) (hm j)
    simp [ha]
  obtain ⟨h₁,_,h₂⟩ := Tariff.small hd hi hh
  refine ⟨i,?_,ht.trans hh⟩
  apply AddMonoidHom.ext;intro d
  rw [S.speed_real v p d,Finset.sum_eq_single i]
  · exact (show a i * S.row i d = S.row i d by rw [h₁,one_mul]).symm
  · intro j _ hn
    have he : S.speed v p j = 0 := le_antisymm (h₂ j hn) (hm j)
    rw [he,zero_mul]
  simp

omit [Fintype I] in
theorem sl_row_eq (S : Smooth V I) {i j k : I} (hr : S.row k = S.row i + S.row j)
    (d : L4) : 2*(S.sl i d+S.sl j d-S.sl k d) = S.D z i + S.D z j - S.D z k := by
  simp only [D,sl,hr,AddMonoidHom.add_apply];ring

end Oda.Concrete.Smooth

