import J13

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Side
variable (A : S.Side z u p)
    (hd : ∀ i, 3 ≤ S.D z i) (hp : S.foreignRow z p) (hn : ¬ S.correction z)
include hd

include hp hn in
theorem align (B : S.Side z u (-p)) (hq : S.foreignRow z (-p))
    (ha : A.owes a) (hma : neg (S.D z) a = 3) :
    A.loss + B.loss ≤ 4 * value (S.D z) u := by
  have ha' := A.tiny hd hp hn ha hma
  have hv := A.low hd
  have hw := B.general hd hq
  rcases B.hx.eq_or_lt with h|h
  · linarith [A.hx]
  obtain ⟨b,hb⟩ := B.first h
  rcases Tariff.neg_cases (a:=a) hd with h'|⟨i,hi,hi'⟩
  · omega
  have he : S.D z i = 3 := le_antisymm (hi'.trans_eq hma) (hd i)
  have hh := A.clash hd B ha hb h hi (by omega) (by omega) hn
  rw [he] at hh
  norm_num at hh
  have hlow := hb.1.one hd
  rcases hh with h₁|h₁|h₁
  · rcases hlow.eq_or_lt with e|e
    · have h₂ := B.tiny hd hq hn (a:=b) hb e.symm
      rw [←e] at h₁;norm_num at h₁;linarith [A.hx,B.hx]
    have h₂ : (4:ℝ) ≤ neg (S.D z) b := by exact_mod_cast (show 4 ≤ neg (S.D z) b by omega)
    nlinarith [A.hx]
  · linarith
  linarith [A.hx]

include hp hn in
theorem together (B : S.Side z u (-p)) (hq : S.foreignRow z (-p))
    (ht : 2 * value (S.D z) u < A.loss) :
    A.loss + B.loss ≤ 4 * value (S.D z) u := by
  have ha' := A.general hd hp
  have hv := A.low hd
  have hw := B.general hd hq
  have hx : 0 < A.x := by linarith [A.nn hd]
  obtain ⟨a,ha⟩ := A.first hx
  have hm := ha.1.one hd
  by_cases h : neg (S.D z) a = 3
  · exact A.align hd hp hn B hq ha h
  have ha₄ : neg (S.D z) a = 4 := by
    by_contra h';exact ht.not_ge (A.large hd hp hn ha (by omega))
  have hu := A.four hd hp ha ha₄ ht
  have h₀ := A.weighted hd ha ha₄.ge;norm_num at h₀
  rcases B.hx.eq_or_lt with h|h
  · linarith
  obtain ⟨b,hb⟩ := B.first h
  have h₁ := hb.1.one hd
  by_cases he : neg (S.D z) b = 3
  · rw [add_comm]
    have H := B.align (a:=b) hd hq hn
    rw [neg_neg] at H;exact H A hp hb he
  rcases Tariff.neg_cases (a:=a) hd with h'|⟨i,hi,hi'⟩
  · omega
  have he' := (Tariff.small_neg hd hi (by omega)).2.1
  have hh := A.clash hd B ha hb h hi (by omega) he' hn
  rw [←he',ha₄] at hh
  norm_num at hh
  rcases hh with hm'|hm'|hm'
  · have h₂ : (4:ℝ) ≤ neg (S.D z) b := by exact_mod_cast (show 4 ≤ neg (S.D z) b by omega)
    nlinarith
  · linarith
  linarith

end Side

end Oda.Concrete.Smooth

