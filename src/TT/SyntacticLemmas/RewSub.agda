module TT.SyntacticLemmas.RewSub where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma
open import TT.SyntacticLemmas.NxtRew
open import TT.SyntacticLemmas.WknRew

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ) → Data (Γ , T₁)

  info : GenericLemmaInfo Data
  info .lhs (mk σ T₁ T₂) = rew T₁ T₂ ⨟ σ , T₂ ⨟ end
  info .rhs (mk σ T₁ T₂) = σ , T₁ ⨟ rew (T₁ [ σ ]) (T₂ [ σ ]) ⨟ end

  info .case-Γ-𝟙 Γ (mk σ T₁ T₂) =
    refl
  info .case-z-𝟙 Γ A (mk σ T₁ T₂) =
    refl
  info .case-s-𝟙 Γ A (mk σ T₁ T₂) v =
    begin
      v [ σ ] [ wkn (T₂ [ σ ]) ]
    ≅⟨ wkn-rew-var⊎trm (v [ σ ]) _ _ _ ⟨
      v [ σ ] [ wkn (A [ σ ]) ] [ rew (A [ σ ]) (T₂ [ σ ]) ]
    ∎
  info .case-s-te
               Γ (mk σ T₁ T₂) Δ A v te
               hrec-Δ hrec-A hrec-v =
    begin
      v [ tele te (rew T₁ T₂) ]
        [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
        [ wkn (A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]) ]
    ≅⟨ ≅-ops-var⊎trm hrec-Δ hrec-v (≅-ops-wkn hrec-Δ hrec-A) ⟩
      v [ tele te (σ , T₁) ]
        [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
        [ wkn (A [ tele te (σ , T₁) ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]) ]
    ≅⟨ nxt-rew-var⊎trm (v [ tele te (σ , T₁) ]) _ _ _ ⟨
      v [ tele te (σ , T₁) ]
        [ wkn (A [ tele te (σ , T₁) ]) ]
        [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) , A [ tele te (σ , T₁) ] ]
    ∎
    
  module Lemmas = MkGenericLemmas Data info

rew-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ Δ [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-sub-ctx Δ σ T₁ T₂ te = Lemmas.generic-lemma-ctx (mk σ T₁ T₂) Δ te

rew-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ v [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-sub-var v σ T₁ T₂ te = Lemmas.generic-lemma-var (mk σ T₁ T₂) v te

rew-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ A [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-sub-typ A σ T₁ T₂ te = Lemmas.generic-lemma-typ (mk σ T₁ T₂) A te

rew-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ t [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-sub-trm t σ T₁ T₂ te = Lemmas.generic-lemma-trm (mk σ T₁ T₂) t te

rew-sub-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → x [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ x [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-sub-var⊎trm x σ T₁ T₂ te = Lemmas.generic-lemma-var⊎trm (mk σ T₁ T₂) x te
