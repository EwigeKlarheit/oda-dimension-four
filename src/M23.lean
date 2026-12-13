import M22

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R
theorem elsewhere (H₁:S.Reaches z i (B a) n (X a)) (H₂:S.Reaches z i (B b) n (X b))
    {d:R4} (hi:S.normal i d=0) (hd:0<extend n d) :
    ∃l,B l=B a ∧ l≠a ∧ l≠b ∧
      ∀r:L4→+ℤ,S.Legal z i (B l) r (r (X l)) → extend r d<0:=by
  have h₀:d≠0:=by rintro rfl;rw [map_zero] at hd;linarith
  obtain ⟨l,hl,ht⟩:=A.force R (B a) h₀ hi
  have hn:¬S.Reaches z i (B l) n (X l):=by
    intro hn
    obtain ⟨m,hm⟩:=exists_int_gt (max 0 (-(extend (N l) d)/extend n d))
    have h₁:0≤m:=by exact_mod_cast (le_trans (le_max_left _ _) hm.le : (0:ℝ)≤m)
    have h₂ : -((extend (N l)) d) < (m:ℝ)*extend n d :=
      (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hm)
    have :=ht _ (hn.add (A.clean l) m h₁)
    rw [map_add,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,zsmul_eq_mul] at this
    linarith
  exact ⟨l,hl,fun e=>hn (e.symm ▸ H₁),fun e=>hn (e.symm ▸ H₂),ht⟩

theorem escape (H₁:S.Reaches z i (B a) n (X a)) (H₂:S.Reaches z i (B b) n (X b))
    {d:R4} (hi:S.normal i d=0)
    (hq:∀l,B l=B a→l≠a→l≠b→extend (N l) d=0) : extend n d=0:=by
  rcases lt_trichotomy (extend n d) 0 with h|h|h
  · obtain ⟨l,hl,ha,hb,ht⟩:=A.elsewhere R H₁ H₂ (d:= -d)
      (by rw [map_neg,hi,neg_zero]) (by rw [map_neg];linarith)
    have :=ht _ (A.clean l)
    rw [map_neg,hq l hl ha hb,neg_zero] at this;linarith
  · exact h
  obtain ⟨l,hl,ha,hb,ht⟩:=A.elsewhere R H₁ H₂ hi h
  exact ((ht _ (A.clean l)).ne (hq l hl ha hb)).elim

end Team

end Oda.Concrete.Smooth

