# Ein Buchstabe von Rang höchstens vier genügt

**Satz.** Für jeden vollständigen deterministischen, stark zusammenhängenden und aperiodischen Automaten auf n ≥ 1 Zuständen mit einem Buchstaben a von Rang höchstens vier gibt es ein Resetwort der Länge höchstens n − 1. Das Alphabet darf beliebig endlich sein. An die Wirkung des Buchstabens auf seinem Bild oder die übrigen Buchstaben werden keine weiteren Anforderungen gestellt.

Das ist ein Teilfall von [Volkov B2](https://arxiv.org/pdf/2508.15655#page=12). Im Beweis wird der Satz `connected_min_le_three` von Qwert-ly aus [R1, PR 353562](../OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean) für bis zu drei Minimalpunkte benutzt. Die Projektion auf Minimalpunkte stammt ebenfalls aus R1. Die Betrachtung der Rückkehrwirkung eines Wortes auf ein kleines Bild ist mit der [Rangreduktion von winsid96](https://github.com/lefttosolve2/open-math-agents/pull/395667) verwandt. Dort werden Austritte aus Fasern über alle Zustände gezählt. Hier werden nur Minimalpunkte gezählt. Zusätzlich wird ausgenutzt, dass nach einem gezielt gewählten Austritt entweder ein festgelegter Punkt unter dem Bild liegt oder zwei identische Rückkehrwörter bereits synchronisieren.

## Induktion und Vorarbeiten

Für n = 1 genügt das leere Wort. Im Induktionsschritt sei die Behauptung falsch. Wähle eine minimale nichttriviale Kongruenz E. Ihre c < n Blöcke tragen nach [Atomordnung.lean](../Atomordnung.lean) eine nichttriviale stabile partielle Ordnung R, deren Vergleichskomponenten genau die E-Blöcke sind. Der Quotient ist stark zusammenhängend und aperiodisch. Das Bild des Buchstabens im Quotienten ist das Bild von Qa unter der Projektion auf die Blöcke, also von Rang höchstens vier. Nach Induktion gibt es ein Quotientenresetwort der Länge höchstens c − 1.

Damit gelten die [Hindernisse für diesen Quotienten](Obstructions.de.md), unabhängig vom Verhalten anderer Quotienten. Jeder Block hat mindestens zwei Zustände und das Bild jedes Blocks unter a enthält vier verschiedene Punkte

    x ≤ y,    z ≤ y,    z ≤ w,    x und z unvergleichbar,    y und w unvergleichbar.

Dies folgt aus der Unmöglichkeit einer gemeinsamen Schranke nach einem Buchstaben und dem Vierpunkteargument aus [Vierer.lean](../Vierer.lean). Weil ganz Qa höchstens vier Punkte hat, besteht S = Qa genau aus diesen vier Punkten.

Orientiere die Ordnung so, dass die Zahl m der Minimalpunkte höchstens so groß ist wie die Zahl M der Maximalpunkte. Es gelten 2c ≤ m und 2c ≤ M. Da jeder Block zusammenhängend mit mindestens zwei Zuständen ist, kann kein Punkt zugleich minimal und maximal sein. Somit ist m + M ≤ n. Für m ≤ 3 ist c = 1 und der zitierte Satz aus R1 ergibt bereits ein kurzes Resetwort. Es bleibt

    4 ≤ m ≤ M,    m + M ≤ n.

## Was an dem Viererbild gebraucht wird

Jeder Punkt von S liegt über x oder z. Diese beiden unvergleichbaren Punkte haben eine gemeinsame obere Schranke y. Jeder Punkt in S, der strikt über x oder z liegt, ist maximal in S. Die mögliche zusätzliche Relation x ≤ w ist erlaubt.

Betrachte ein Wort v und setze h = va. Angenommen, xh ≥ z. Dann gilt eine der folgenden Alternativen.

* Falls zh ≥ z, liegt das ganze Bild Qah = Sh nach der Wirkung von h über z. Genauer gilt Qah = Sh ⊆ ↑z.
* Falls zh nicht über z liegt, gilt Qahh = {xh}.

Für die zweite Aussage beachte zunächst zh ≥ x, da zh in S liegt. Falls xh = z, wäre zh = x ein verbotener Tausch. Wäre stattdessen zh strikt über x, so wäre es maximal in S. Aus zh ≤ yh folgte dann zh = yh ≥ xh = z, ein Widerspruch. Somit liegt xh strikt über z, ist also maximal in S. Wegen xh ≤ yh ist yh = xh. Daher x ≤ zh ≤ xh. Es folgt xhh ≥ xh und zhh ≥ xh. Beide Bilder sind gleich xh wegen dessen Maximalität in S. Dasselbe gilt für alle Elemente von Shh, denn jeder Punkt von S liegt über x oder z.

Die Rechnung ist symmetrisch in x und z. Sie benutzt die übrigen beiden Punkte nur über die drei genannten Ordnungseigenschaften.

## Ein gezielter Weg mit wenigen Schritten

Schreibe L für die Menge der globalen Minimalpunkte und definiere

    Aₓ = {i ∈ L | ia ≥ x},    A_z = {i ∈ L | ia ≥ z}.

Die beiden Mengen überdecken L. Ist A_z nicht leer, so gibt es ein Wort v mit |v| ≤ m − |A_z| und xva ≥ z. Wähle dazu einen Minimalpunkt unter x und projiziere jeden Buchstabenschritt auf irgendeinen Minimalpunkt unter dem tatsächlichen Übergang. Der projizierte Weg bleibt unter dem tatsächlichen Weg. Ein Weg von einem Minimalpunkt zu einem Minimalpunkt endet wegen der Minimalität seines Ziels auch nach Projektion am gleichen Ziel. Die Projektion ist somit stark zusammenhängend. Ein kürzester Weg der Projektion nach A_z hat höchstens m − |A_z| Schritte. Der wirkliche Weg von x liegt am Ende über einem Punkt i von A_z, also gilt xva ≥ ia ≥ z.

Wähle z als dasjenige der beiden möglichen Ziele, für das |A_z| größer ist. Bei Gleichstand wähle das von x und z, das in weniger Schritten einen globalen Maximalpunkt erreichen kann, und nenne es z. Setze r = m − |A_z|. Dann gilt 2r ≤ m.

## Längenrechnung

Im zweiten Fall der obigen Alternative setzt ahh zurück. Es hat Länge höchstens 3 + 2r ≤ 3 + m ≤ n − 1.

Im ersten Fall setzt ah gefolgt von einem Weg von z zu irgendeinem globalen Maximalpunkt zurück. Bei ungleichen Größen gilt 2r < m, also r + 3 ≤ M wegen M ≥ m ≥ 4. Die Länge ist höchstens

    2 + r + n − M ≤ n − 1.

Bei gleichen Größen gilt r + 2 ≤ M. Von x und z aus hat der kürzere Weg zu irgendeinem Maximalpunkt höchstens n − M − 1 Schritte. Auf einem solchen Weg kommen vor dem Ziel nur verschiedene Nichtmaximalpunkte vor. Der jeweils andere Startpunkt kann dabei nicht vorkommen, da dessen Restweg sonst kürzer wäre. Beide Startpunkte sind nicht maximal, da sie unter y liegen und voneinander unvergleichbar sind. Die gezielte Wahl von z liefert daher

    2 + r + n − M − 1 ≤ n − 1.

In allen Fällen erhalten wir einen Widerspruch. ∎

## Stärkere Präordnungsfassung

Für jede stabile Präordnung T auf Q darf ein eigener Buchstabe a gewählt werden. Es genügt, dass auf S = Qa jeweils eine der folgenden Bedingungen zutrifft.

1. Aus x ≤ y, z ≤ y, z ≤ w in S folgt die Vergleichbarkeit von x,z oder y,w.
2. Es gibt zwei unvergleichbare Punkte x,z mit gemeinsamer oberer Schranke, so dass jedes Element von S über x oder z liegt. Jedes Element von S, das strikt über x oder z liegt, ist maximal in S. Bei einer Präordnung bedeutet „maximal“ hier, dass ein über ihm liegendes Element von S auch unter ihm liegt.

Die drei Hilfspunkte x,z und die gemeinsame Schranke in 2 dürfen in Q liegen. Zieht man eine stabile Präordnung des Quotienten zurück und projiziert alle Zeugen, bleiben die angegebenen Bedingungen erhalten. Damit ist die Voraussetzung unter Quotientenbildung abgeschlossen. Im Induktionsschritt wird T erst nach der Wahl der günstigen Orientierung verwendet. Der Fall 1 scheidet im angenommenen Gegenbeispiel durch das erzwungene Vierertupel aus. Im Fall 2 gilt der obige Beweis ohne Rangannahme.

Bei Rang höchstens vier ist die Bedingung immer erfüllt. Wenn 1 fehlschlägt, sind die vier Punkte verschieden und erschöpfen S. Die drei Vergleiche und zwei Unvergleichbarkeiten erzwingen 2, auch wenn T nur eine Präordnung ist.

## Bedeutung und Grenze

Das Argument für die zwei unteren Punkte ist lokal und lässt sich auch für größere Bilder verwenden, sofern die drei genannten Ordnungseigenschaften gelten. Zusätzlich müssen die globale Zählung 4 ≤ m ≤ M und die Disjunktheit der Extremmengen vorliegen. Für Rang fünf kann ein echter Zwischenpunkt auftreten. Dann folgt aus xh > z die Maximalität von xh im Bild nicht mehr. Die Behauptung für alle Automaten ist durch diesen Beweis nicht entschieden.
