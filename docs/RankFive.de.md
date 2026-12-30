# Rang fünf als Teilfall von Volkov B2

**Satz.** Ist ein vollständiger deterministischer, stark zusammenhängender, aperiodischer Automat auf n ≥ 1 Zuständen gegeben und hat wenigstens ein Buchstabe Rang höchstens fünf, dann gibt es ein Resetwort der Länge höchstens n − 1. Der Satz ist in [FuenfRang.lean](../FuenfRang.lean) als Fuenf.rank_five formalisiert.

Die erste Papierfassung verwendete bei vier globalen Minimalpunkten in einer zusammenhängenden Ordnung das [computerunterstützte Argument von vavo](https://github.com/vavo/open-math-agents-submissions/blob/c424f09ca7789495389c3e2795be7c406cc03e91/research/dual-reset-2866/four.md). Die fertige Lean-Fassung benutzt stattdessen eine eigene engere Rechnung. [FuenfRand.md](FourMinima.de.md), [VierPaar.md](TargetPair.de.md) und [Schranken.md](Bounds.de.md) enthalten deren Begründung und die Abgrenzung zur Vorarbeit von vavo. Die direkte Projektion auf Minimalpunkte und die Orbitargumente gehen auf Qwert-ly aus [R1, PR 353562](../OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean) zurück. Dessen formal bewiesene Hilfssätze über höchstens drei Minimalpunkte und die Stabilisierung eines Orbits werden ausdrücklich importiert. Für drei Punkte orientiert sich die unten neu ausgeführte Hilfsaussage an der Längenrechnung von winsid96 in [R2.H1.R1](https://github.com/lefttosolve2/open-math-agents/pull/398189).

## Voraussetzungen im Induktionsschritt

Wie beim [Rang-vier-Satz](RankFour.de.md) genügt das leere Wort für n = 1. Im Induktionsschritt nehme man an, dass es kein kurzes Resetwort gibt. Die Bedingung Rang höchstens fünf geht auf Quotienten über. Wähle ein Kongruenzatom E mit c Blöcken und eine zugehörige stabile partielle Ordnung mit zusammenhängenden Blöcken. Wähle die Richtung so, dass die Zahl m der globalen Minimalpunkte höchstens so groß ist wie die Zahl M der globalen Maximalpunkte. Die [Quotientenrechnung](Obstructions.de.md) ergibt

    2c ≤ m ≤ M,    m + M ≤ n.

Für m ≤ 3 liegt nur ein Block vor, also greift Qwert-ly. Bei m = 4 greift die gesondert bewiesene [Randrechnung](FourMinima.de.md). Sie ist unabhängig von der Anzahl c der Blöcke. Der weitere Beweis behandelt daher m ≥ 5.

Fixiere einen Buchstaben a mit S = Qa und |S| ≤ 5. Für jeden Block B enthält das zusammenhängende Bild Ba wenigstens vier Punkte. Sonst hätte es eine gemeinsame Schranke, im Widerspruch zur Quotientenrechnung. Je zwei Mengen Ba schneiden sich wegen 4 + 4 > 5. Daher ist auch S zusammenhängend. Es hat weder gemeinsame obere noch gemeinsame untere Schranke. Insbesondere liegen in S mindestens zwei Minimalpunkte und zwei Maximalpunkte der induzierten Ordnung. Die Extrempunkte in S brauchen keine globalen Extrempunkte zu sein.

Ein Wort mit Länge höchstens m − 1 darf kein nach oben oder unten beschränktes Gesamtbild haben. Eine entsprechende Schranke erreicht ein entgegengesetztes globales Extremum in höchstens n − m Schritten. Für eine gemeinsame **untere** Schranke gilt sogar die Grenze M − 1.

## Weg auf Minimalpunkten

L sei die Menge aller globalen Minimalpunkte. Wie in [ZweiUnten.lean](../ZweiUnten.lean) projiziere jeden Buchstabenschritt auf einen beliebigen Minimalpunkt unter dem tatsächlichen Bild. Die Projektion auf L ist stark zusammenhängend und bleibt unter der wirklichen Bahn. Für jede nichtleere Teilmenge T von L und jeden Zustand i erreicht man also in höchstens m − |T| Schritten einen Punkt über einem Mitglied von T. Bei zwei verschiedenen projizierten Startpunkten sinkt das Minimum der beiden Weglängen auf höchstens max(0,m − |T| − 1). Dies folgt, weil auf einem kürzesten Weg von einem der beiden Starts vor dem ersten Treffer der jeweils andere Start fehlen muss.

Wir betrachten Rückkehrwörter h = va. Sie schicken ganz Q in S. Ist i der gewählte Ausgangspunkt und endet der projizierte v-Weg bei t, so gilt ih ≥ ta. Für jedes Minimum u von S existiert wenigstens ein t in L mit ta = u. Wähle ein beliebiges Urbild von u und darunter einen globalen Minimalpunkt.

## Fall 1. Zwei Minima im Bild

Seien x,z die beiden Minimalpunkte von S. Jeder Punkt in S liegt über x oder z. Es gibt eine gemeinsame obere Schranke in S, denn sonst würden die beiden Mengen der Punkte über x bzw. z den Vergleichsgraphen trennen.

Die beiden Mengen der t in L mit ta ≥ x bzw. ta ≥ z überdecken L. Nenne das Ziel mit der größeren Menge z. Es gibt ein Wort v der Länge höchstens ⌊m/2⌋ mit xh ≥ z für h = va. Dann hat ah Länge höchstens 2 + ⌊m/2⌋ ≤ m − 1.

Wir zeigen, dass Sh beschränkt ist. Sonst sind xh und zh unvergleichbar, denn sie liegen gemeinsam unter allen Punkten des Bildes in dem Sinn, dass jeder Punkt über mindestens einem der beiden liegt. Es muss zh ≥ x gelten, während xh nicht über x und zh nicht über z liegt. Mindestens eines der Bilder ist ein echter Zwischenpunkt. Andernfalls würden x und z vertauscht. Tatsächlich kann keines der beiden Bilder ein Maximalpunkt von S sein, denn sie haben eine gemeinsame obere Schranke in S und sind unvergleichbar.

Damit hat S genau fünf Punkte. Es enthält die zwei Minima x,z, genau einen Zwischenpunkt i und zwei Maxima y,w. Nach möglichem Tausch der Namen x,z gilt

    xh = z,    zh = i,    x < i,    z ≰ i.

Das Bild Sh enthält x nicht, denn x liegt weder über z noch über i. Da Sh zusammenhängend und unbeschränkt wäre, hätte es mindestens vier Punkte. Es enthält also y und w. Jeder Punkt von S liegt unter y oder w. Folglich müssen yh und wh die beiden Maxima y,w abdecken. Die Aperiodizität erzwingt yh = y und wh = w.

Für u in S sei N(u) die Menge der Punkte aus {y,w} über u. Weil h die Maxima festhält und x < i gilt,

    N(x) ⊆ N(z) ⊆ N(i) ⊆ N(x).

Da jedes Maximum über einem Minimum liegt, sind alle drei Mengen {y,w}. Nun liegt ih über xh = z. Es kann nicht z sein, denn sonst würden z und i vertauscht. Also ist ih eines von y,w. Zugleich liegt ih unter beiden festgehaltenen Maxima. Das ist unmöglich.

## Fall 2. Drei Minima und zwei Maxima im Bild

Nun bestehen alle fünf Punkte von S aus drei Minima und zwei Maxima Y,W. Jede strikte Vergleichskette hat höchstens zwei Punkte. Die beiden Maxima haben einen gemeinsamen unteren Nachbarn, da S zusammenhängend ist.

Für M ≤ 2m − 4 greift die duale Rechnung aus [VierRang.md](RankFour.de.md). Auf der Seite mit zwei Ankern gibt es M globale Maxima. Für das größere der beiden Ziele braucht der Weg r ≤ ⌊M/2⌋ Schritte. Bei ungleichen Zielgrößen gilt 2r < M, also r + 3 ≤ m. Bei Gleichstand ist r + 2 ≤ m und der schnellere der beiden Wege von Y,W zu einem globalen Minimalpunkt spart einen Schritt. Im zweiten Durchgang beträgt die Länge höchstens 2r + 3 ≤ M + 3 ≤ n − 1. Es bleibt

    M ≥ 2m − 3,    m ≥ 5.

**Kurze Rückkehrwörter halten Y und W fest.** Sei h = va mit |v| ≤ m − 3. Ändert h einen der oberen Punkte, haben Yh und Wh eine gemeinsame obere Schranke in S. Sind beide Maximalpunkte und verschieden, wäre die einzige mögliche Änderung eine Vertauschung. Ist eines der beiden Bilder ein Minimalpunkt, wird dieses wegen der gemeinsamen unteren Schranke vom anderen Bild dominiert. Also wäre Sh nach oben beschränkt, was der Länge von ah widerspricht.

Sei C die nichtleere Menge der Minimalpunkte von S, die unter beiden Maxima liegen. Jedes dieser kurzen Rückkehrwörter bildet C in sich ab. Setze

    T = {t ∈ L | ta ∈ C}.

Dann gilt |T| ≥ m − 2. Sonst gäbe es ausgehend von einem Punkt i in C einen projizierten Weg v in höchstens m − 3 Schritten zu einem t außerhalb T. Der Punkt ih in C läge über ta. Das ist unmöglich, weil ih minimal in S ist und ta nicht zu C gehört.

### Ein gemeinsamer Nachbar

Sei C = {z} und x,y seien die anderen beiden Minima. Jeder ihrer Urbildbereiche in L enthält wenigstens einen Punkt. Daher ist |T| = m − 2. Wähle globale Minimalpunkte unter x und y. Sind es dieselben, so erreicht ihr gemeinsamer projizierter Weg in höchstens zwei Schritten T. Eine Rückkehr nach S legt dann alles über z. Sonst kann man die Namen so wählen, dass ein v-Weg von x in höchstens einem Schritt T erreicht. Von y braucht man höchstens zwei Schritte. Die entsprechenden Rückkehrwörter f und g haben Länge höchstens zwei bzw. drei und halten z fest. Es gilt xf ≥ z und yg ≥ z.

Falls yf ≥ z, genügt af als Weg zu einer gemeinsamen unteren Schranke. Andernfalls ist yf eines von x,y, da beide Maximalpunkte über z liegen. Bei yf = x genügt aff, bei yf = y genügt afg. Die Kosten sind höchstens sechs und damit höchstens M − 1.

### Zwei gemeinsame Nachbarn

Schreibe C = {x,z}, der übrige Minimalpunkt sei y. Ein g der Länge höchstens 1 + m − |T| erreicht von y aus einen Punkt über C und bildet C in sich ab. Wähle i in C mit höchstens ⌊|T|/2⌋ Urbildern in L. Ein projizierter Weg von i aus verlässt diese Urbildmenge in höchstens ⌊|T|/2⌋ Schritten. Diese Zahl ist höchstens m − 3, da m ≥ 5. Das entsprechende Rückkehrwort f muss i bewegen und C in sich abbilden. Weil es keinen Tausch erzeugt, ist f auf C konstant.

Damit hat agf eine gemeinsame untere Schranke. Die Kosten sind höchstens

    3 + m − |T| + ⌊|T|/2⌋ ≤ 4 + ⌊m/2⌋ ≤ 2m − 4 ≤ M − 1.

### Drei gemeinsame Nachbarn

Die Menge C besteht aus allen drei Minimalpunkten von S. Für i in C sei bᵢ die Zahl der t in L mit ta = i. Alle drei Zahlen sind positiv und ihre Summe ist höchstens m. Für bᵢ ≤ m − 3 findet man ein kurzes Rückkehrwort fᵢ mit |fᵢ| ≤ bᵢ + 1 und ifᵢ ≠ i. Erreiche das Komplement der entsprechenden Urbildmenge wie eben. Jedes dieser Wörter bildet C in sich ab.

Wenn alle drei Zahlen höchstens m − 3 sind, wähle i mit kleinster Zahl und nenne ifᵢ den Punkt j. Wähle als zweiten Ausgangspunkt den verbleibenden Punkt k. Die beiden Wörter fᵢ und fₖ bewegen verschiedene Ausgangspunkte, mindestens eines von ihnen zum dritten Punkt j. Die Summe bᵢ + bₖ ist höchstens m − 1. Bei m = 5 ist sie sogar höchstens drei, da bᵢ = 1 und bₖ ≤ 2.

Andernfalls hat ein Punkt j genau m − 2 Urbilder, die beiden anderen i,k haben je eines. Erreiche ausgehend von i in höchstens zwei projizierten Schritten die Urbildmenge von j. Das zugehörige Rückkehrwort f bewegt i nach j, denn if liegt in C und über dem in S minimalen Punkt j. Nimm als zweites Wort fₖ. Die beiden Weglängen vor dem angehängten a summieren sich auf höchstens drei.

In beiden Fällen liefert die unten bewiesene Dreipunktaussage eine auf C konstante Fortsetzung zu Kosten von höchstens der Summe der beiden Wortlängen. Vorangestellt wird ein einziges a. Die Gesamtkosten bis zur gemeinsamen unteren Schranke betragen bei m = 5 höchstens sechs und bei m ≥ 6 höchstens m + 2. Beides liegt bei höchstens 2m − 4 ≤ M − 1.

## Dreipunktaussage

Sei C = {p,q,r} unter den Wirkungen zweier Wörter f,g abgeschlossen. Es gelte pf ≠ p und qg ≠ q sowie pf = r oder qg = r. Dann ist eines der Wörter ff, fg, gf, gg auf C konstant und hat Länge höchstens |f| + |g|. Dies ist die hier benötigte lokale Fassung der Idee aus [winsid96, shorter_first](https://github.com/lefttosolve2/open-math-agents/pull/398189).

Nach möglichem Tausch von f,g und p,q sei f das kürzere Wort. Falls ff konstant ist, sind wir fertig. Sonst hat f auf den drei Punkten genau zwei Fixpunkte. Denn bei nur einem Fixpunkt wäre nach zwei Schritten alles dort und ein nichttrivialer Zyklus ist ausgeschlossen. Damit hält f die Punkte q und r fest.

Ist pf = q, so ist qg = r. Wäre rg in {p,q}, so würde gf die beiden Punkte q,r vertauschen. Daher rg = r und fg ist konstant.

Ist pf = r, so gilt qgf = r. Bei rg = q würde gf wieder q,r vertauschen. Falls pg ≠ q, schickt gf deshalb alle drei Punkte nach r. Bleibt pg = q. Dann ist qg = r, da ein Tausch p,q verboten ist. Es muss rg = r gelten, denn die beiden anderen Möglichkeiten liefern einen Dreierzyklus oder einen Tausch. Also ist fg konstant. ∎

## Stand der Formalisierung

Der [formale Satz](../FuenfRang.lean) verwendet für m = 4 die drei vollständig im Lean-Kernel geprüften Falltabellen. Eine frühere allgemeinere Rechnung mit Profilen ist dafür entbehrlich.
