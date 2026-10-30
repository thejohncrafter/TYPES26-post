module TT.SyntacticLemmas.RewComp where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ) → Data (Γ , T₁)

  info : GenericLemmaInfo Data
  info .lhs (mk T₁ T₂ T₃) = rew T₁ T₂ ⨟ rew T₂ T₃ ⨟ end
  info .rhs (mk T₁ T₂ T₃) = rew T₁ T₃ ⨟ end

  info .case-Γ-𝟙 Γ (mk T₁ T₂ T₃) =
    refl
  info .case-z-𝟙 Γ A (mk T₁ T₂ T₃) =
    refl
  info .case-s-𝟙 Γ A (mk T₁ T₂ T₃) v =
    refl
  info .case-s-te
               Γ (mk T₁ T₂ T₃) Δ A v te
               hrec-Δ hrec-A hrec-v =
    ≅-var⊎trm-inj₁ (≅-ctx-, hrec-Δ hrec-A)
                   (≅-var-s hrec-Δ hrec-A
                            (inj-var⊎trm-inj₁ hrec-Δ hrec-v))

  module Lemmas = MkGenericLemmas Data info

rew-comp-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ Δ [ tele te (rew T₁ T₃) ]
rew-comp-ctx Δ T₁ T₂ T₃ te = Lemmas.generic-lemma-ctx (mk T₁ T₂ T₃) Δ te

rew-comp-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → v [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ v [ tele te (rew T₁ T₃) ]
rew-comp-var v T₁ T₂ T₃ te =
  inj-var⊎trm-inj₁ (rew-comp-ctx _ T₁ T₂ T₃ te)
                   (Lemmas.generic-lemma-var (mk T₁ T₂ T₃) v te)

rew-comp-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ A [ tele te (rew T₁ T₃) ]
rew-comp-typ A T₁ T₂ T₃ te = Lemmas.generic-lemma-typ (mk T₁ T₂ T₃) A te

rew-comp-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ t [ tele te (rew T₁ T₃) ]
rew-comp-trm t T₁ T₂ T₃ te = Lemmas.generic-lemma-trm (mk T₁ T₂ T₃) t te

rew-comp-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (T₁ T₂ T₃ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → x [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (rew T₂ T₃) ]
  ≅ x [ tele te (rew T₁ T₃) ]
rew-comp-var⊎trm x T₁ T₂ T₃ te = Lemmas.generic-lemma-var⊎trm (mk T₁ T₂ T₃) x te
