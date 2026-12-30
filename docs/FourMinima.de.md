# Isolierung des Vierminimafalls bei Rang fünf

Diese Ergänzung zum [Papierbeweis](RankFive.de.md) vermeidet eine formale Übernahme der vollständigen Vierprofilrechnung. Sie setzt nur den engeren [Vierpunktefall mit einem Zielpaar](TargetPair.de.md) und einen Fall mit einem früh erreichten unteren Punkt voraus. Die drei endlichen Zertifikate benötigen zusammen 52 Suchknoten.

Es seien m = 4 ≤ M. Wegen der Blockzählung sind die globalen Minimalpunkte und Maximalpunkte disjunkt. Das Fünferbild S = Qa ist zusammenhängend und besitzt mindestens zwei Minimalpunkte und zwei Maximalpunkte. Hat es zwei Minimalpunkte, gilt die Voraussetzung des Zielpaars. Hat es drei und liegen zwei davon über einem gemeinsamen Zustand, gilt dieselbe Voraussetzung. Es bleibt der Fall, dass die drei Minimalpunkte in S paarweise keine gemeinsame untere Schranke besitzen.

Nun enthält S genau die drei Minimalpunkte und zwei Maximalpunkte Y,W. Bei M = 4 gilt die duale Zweiankerrechnung. Im Folgenden betrachten wir M ≥ 5.

Wie im Haupttext sei C die Menge der gemeinsamen unteren Nachbarn von Y,W und T die Menge der globalen Minimalpunkte t mit ta ∈ C. Ein Wort h = va mit |v| ≤ 1 hält beide Maxima fest und sendet C in sich. Insbesondere gilt |T| ≥ 2. Zu verschiedenen Minimalpunkten x,y in S wähle globale Minimalpunkte p,q mit p ≤ x und q ≤ y. Sie sind wegen der Annahme verschieden. Für jede Zweiermenge F globaler Minimalpunkte kann man deshalb von x oder von y aus F projiziert in höchstens einem Schritt erreichen. Jedes Minimum x in S besitzt wenigstens einen globalen Minimalpunkt t mit ta = x.

## Ein gemeinsamer Nachbar

Ist C = {z}, haben die beiden übrigen Minimalpunkte x,y je genau ein Urbild unter den globalen Minimalpunkten. Wegen |T| ≥ 2 erreicht man nach Wahl der Namen mit f = va, |v| ≤ 1, einen Punkt xf ≥ z. Ist yf ≥ z, genügt af. Ist yf = x, genügt aff. Sonst gilt yf = y, weil nur x und y außerhalb des oberen Bereichs von z liegen.

Ein g = ua mit |u| ≤ 1 kann y bewegen. Erreiche das Komplement seiner einelementigen Urbildmenge. Dann ist yg ≥ z oder yg = x. Im ersten Fall genügt afg. Im zweiten kann xg wegen der Aperiodizität nicht y sein. Somit schickt g alle drei Minima über z oder auf x, und agf genügt. Die Länge ist höchstens fünf.

## Zwei gemeinsame Nachbarn

Ist C = {x,z}, so muss |T| ≥ 3 gelten. Andernfalls wäre das Komplement von T eine Zweiermenge. Von x oder z aus wäre es in höchstens einem projizierten Schritt erreichbar. Das widerspricht der Abgeschlossenheit von C und der Minimalität seiner Punkte in S.

Für den übrigen Minimalpunkt y gilt daher, dass er unter einem g = va mit |v| ≤ 1 über einen Punkt aus C gelangt. Einer der Punkte aus C hat nur ein Urbild unter den vier globalen Minimalpunkten. Ein f = ua mit |u| ≤ 1 bewegt ihn, ist auf C also konstant. Es genügt agf der Länge höchstens fünf.

## Drei gemeinsame Nachbarn

Jeder Minimalpunkt von S hat mindestens ein Urbild unter den vier globalen Minimalpunkten. Haben alle nur eines, kann man jeden in einem Rückkehrwort der Länge höchstens zwei bewegen. Bewege x nach z und dann den dritten Punkt y mit einem zweiten Wort. Die Dreipunktaussage aus [Drehung.lean](../Drehung.lean) genügt.

Hat z zwei Urbilder, wird diese Zweiermenge von einem der anderen beiden Punkte x,y in höchstens einem projizierten Schritt getroffen. Nenne diesen Ausgangspunkt x. Das Rückkehrwort sendet x dann tatsächlich nach z, weil sein Bild in C liegt und über z liegen muss. Bewege y über das Komplement seines einzigen Urbildes. Wieder betragen die Kosten bis zur unteren Schranke höchstens fünf.

## Zusätzliche Reichweite

Für M ≥ 6 reichen alle drei Rechnungen unmittelbar, da die Gesamtlänge bis zur gemeinsamen unteren Schranke höchstens fünf ist. Für M = 5 folgt aus einem solchen Wort das gesättigte Profil (0,1,2,3) nach der [Schrankenrechnung](Bounds.de.md). Kein projizierter Buchstabe springt um mehr als eine Position nach oben, ein Zyklus allein auf 0,1,2 ist unmöglich und der Punkt i ist frühestens nach 5 + i Schritten als Einzelbild erreichbar. Jedes Bild in einem nichttrivialen projizierten Buchstabenzyklus ist auch nach fünf Schritten noch ausgeschlossen. Die [endliche Prüfung](../TafelDicht.lean) durchläuft unter diesen Regeln 41 mögliche Buchstaben und 14 Knoten. [VierDicht.lean](../VierDicht.lean) überträgt den Ausschluss auf den tatsächlichen Automaten.
