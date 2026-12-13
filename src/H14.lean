import H13

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)

theorem mount_side {i : I} {e : L4} (M : P.Mount B i e) {p : R4} (hp : P.body B p)
    (hi : (B i).r p = 0) (X : Row) (he : X.n e ≤ 0) :
    X.r p ≤ (X.s M.x:ℝ) := by
  have hc := M.coords (P.diff hp.1 M.hx.1)
  simp only [Row.diff_real,Row.at_int,M.tight,M.join,hi,Int.cast_zero,sub_zero,
    zero_smul,zero_add] at hc
  have hm := congrArg (extend X.n) hc
  rw [Row.diff_real,Row.at_int,map_smul,smul_eq_mul,extend_at] at hm
  exact sub_nonpos.mp (hm.trans_le (mul_nonpos_of_nonneg_of_nonpos (hp.2 _) (by exact_mod_cast he)))

theorem of_wheel [Fintype I] [Nonempty I] (hb : P.bounded B) (hh : P.wheel B) :
    P.Integral B := by
  have h (p : R4) (hp : P.body B p) (i) (hi : (B i).r p = 0) (X : Row) :
      ∃ m, P.holds B m ∧ (B i).s m = 0 ∧ X.r p ≤ (X.s m:ℝ) := by
    obtain ⟨e,⟨M⟩,⟨N⟩⟩ := hh i
    rcases le_total (X.n e) 0 with ht|ht
    · exact ⟨M.x,M.hx,M.tight,P.mount_side B M hp hi X ht⟩
    exact ⟨N.x,N.hx,N.tight,P.mount_side B N hp hi X (by rw [map_neg];omega)⟩
  refine ⟨?_,h⟩
  intro p hp X
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨e,⟨M⟩,_⟩ := hh i
  have move (d : R4) (hd : d ∈ P.axis) (hne : d ≠ 0) (hs : 0 ≤ extend X.n d) :
      ∃ m, P.holds B m ∧ X.r p ≤ (X.s m:ℝ) := by
    obtain ⟨t,j,ht,hq,_,hj⟩ := P.hit B hb hd hne hp
    obtain ⟨m,hm,_,hm'⟩ := h _ hq j hj X
    rw [Row.along] at hm'
    exact ⟨m,hm,(le_add_of_nonneg_right (mul_nonneg ht hs)).trans hm'⟩
  rcases le_total 0 (extend X.n (embed e)) with ht|ht
  · exact move _ M.inside (e_ne M.nonzero) ht
  exact move _ (P.axis.neg_mem M.inside) (neg_ne_zero.mpr (e_ne M.nonzero))
    (by rw [map_neg];exact neg_nonneg.mpr ht)

theorem real_of_int {x : L4} (hx : P.holds B x) : P.body B (embed x) := by
  refine ⟨hx.1,?_⟩
  intro i;rw [Row.at_int];exact_mod_cast hx.2 i

theorem reaches (hh : P.wheel B) (A : I → Row) (ha : ∀ i, (A i).n = -(B i).n)
    {p : R4} (hp : P.body B p) (hp' : P.body A p) (i : I) : P.reach B (A i) := by
  intro e h he he'
  obtain ⟨f,⟨M⟩,⟨N⟩⟩ := hh i
  rw [ha,AddMonoidHom.neg_apply,neg_eq_zero] at he'
  have run (v : L4) (H : P.Mount B i v) (hv : embed e = embed v) :
      ∃ q, P.body B q ∧ P.body B (q+embed e) ∧ 0 ≤ (A i).r q := by
    refine ⟨_,P.real_of_int B H.hx,?_,?_⟩
    · rw [hv,← map_add];exact P.real_of_int B H.hx'
    have heq : (A i).r (embed H.x) + (B i).r (embed H.x) = (A i).r p + (B i).r p := by
      simp only [Row.r,ha,map_neg,LinearMap.neg_apply];ring
    rw [(B i).at_int,H.tight,Int.cast_zero,add_zero] at heq
    exact (add_nonneg (hp'.2 i) (hp.2 i)).trans heq.ge
  rcases M.step_unique h he he' with h₁|h₁
  · exact run _ M h₁
  exact run _ N (by rw [map_neg,h₁])
end Pad

end Oda.Concrete.Planar

