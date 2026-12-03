"""Export a verified subset of discovery records. Does not assert global coverage."""
from discover24 import *
from angular20 import merge_cells
from adaptive_cover22 import atomic_write

def main():
    records,pending=frontier();old={(Q(r['t']),Q(r['v'])):r for r in records};new={(Q(r['t']),Q(r['v'])):r for r in json.loads((ROOT/'search24_results.json').read_text())};keys={k for c in pending for k in corners(c)};allrecords={**old,**new};vals={k:point_lower(allrecords[k]) for k in keys&set(allrecords)}
    cells=[c for c in pending if all(k in vals for k in corners(c)) and cell_lower(c,vals)>=TARGET];keys={k for c in cells for k in corners(c)}
    atomic_write(ROOT/'joint_extension24.json',{'target':str(TARGET),'cells':[list(map(str,c)) for c in cells],'records':[new[k] for k in sorted(keys-set(old))]})
    merged=merge_cells(cells);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged)
    text=(ROOT/'BlochFresh/CurvatureCover23.lean').read_text().replace('public import BlochFresh.Envelope22','public import BlochFresh.CurvatureCover23');start=text.index('def extensionCells23');end=text.index('\ndef extensionCovered23',start);text=text[:start]+'def extensionCells24 : List (ℝ × ℝ × ℝ × ℝ) := [\n  '+body+'\n]\n'+text[end:];text=text.replace('extensionCovered23','extensionCovered24').replace('extension_boxes23','extension_boxes24').replace('extensionCells23','extensionCells24').replace('cover23.py','cover24.py').replace('lower_from_remainder23','lower_from_remainder24').replace('apply lower_from_remainder22','apply lower_from_remainder23').replace('¬extensionCovered24 t v → ¬(t = 0','¬extensionCovered23 t v → ¬extensionCovered24 t v → ¬(t = 0').replace('hc hd hm hn hz','hc hd hm hn ho hz').replace('hc hd hm hn hx hz','hc hd hm hn ho hx hz')
    (ROOT/'BlochFresh/Frontier24.lean').write_text(text)
    print('searched',len(new),'cells',len(cells),'merged',len(merged),'required',len(keys-set(old)),'fraction',float(1-(area(pending)-area(cells))/Q(3,5)))
if __name__=='__main__':main()
