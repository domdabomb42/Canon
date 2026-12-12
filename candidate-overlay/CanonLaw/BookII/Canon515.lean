import Std

namespace CanonLaw.BookII.Canon515

/- Canon 515: source-scoped rule fragments, not a complete judgment procedure.
   Latin: https://www.vatican.va/archive/cod-iuris-canonici/latin/documents/cic_liberII_la.html
   English: https://www.vatican.va/archive/cod-iuris-canonici/eng/documents/cic_lib2-cann460-572_en.html
   Inputs are adjudicated facts for the SAME legal object, time and context.
   False means the named local conclusion/gate is not established by this rule;
   it does not assert the opposite legal judgment unless the name expressly says so.
   No factual defaults, current consolidation or global precedence are inferred. -/

/-- §3: juridic personality by law. -/
def parishPersonality (legitimatelyErectedParish : Bool) : Bool :=
  legitimatelyErectedParish

/-- [p1] Classification of community; valid erection separate. -/
def parishClassificationGate (stableFaithfulCommunity : Bool) (particularChurch : Bool) (pastorEntrusted : Bool) (underDiocesanBishop : Bool) : Bool :=
  (stableFaithfulCommunity && particularChurch && pastorEntrusted && underDiocesanBishop)

/-- Sufficient local test: fixing underDiocesanBishop = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishClassificationGate_blocked (stableFaithfulCommunity : Bool) (particularChurch : Bool) (pastorEntrusted : Bool) :
    parishClassificationGate stableFaithfulCommunity particularChurch pastorEntrusted false = false := by
  cases stableFaithfulCommunity <;> cases particularChurch <;> cases pastorEntrusted <;> decide

/-- [p2] Erection, suppression and notable alteration; consultation not consent. -/
def parishNotableChangeGate (diocesanBishop : Bool) (presbyteralCouncilHeard : Bool) : Bool :=
  (diocesanBishop && presbyteralCouncilHeard)

/-- Sufficient local test: fixing presbyteralCouncilHeard = false forces the stated result,
    regardless of the other classified inputs. -/
set_option maxHeartbeats 1000000 in
theorem parishNotableChangeGate_blocked (diocesanBishop : Bool) :
    parishNotableChangeGate diocesanBishop false = false := by
  cases diocesanBishop <;> decide

end CanonLaw.BookII.Canon515
