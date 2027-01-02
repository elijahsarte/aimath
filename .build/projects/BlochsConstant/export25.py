"""Export a disjoint exact certificate, excluding failed discovery points."""
from search25 import *
from angular20 import merge_cells

def main():
    records,parents=frontier();old={key(r):r for r in records};new={key(r):r for r in json.loads((ROOT/'search25_results.json').read_text())};d=json.loads((ROOT/'search25_partition.json').read_text());cells=parse_cells(d['cells']);pending=parse_cells(d['uncovered']);keys={k for c in cells for k in corners(c)}
    assert not set(old)&set(new),'Upgraded old points require a separately registered override; no silent replacement.'
    atomic_write(ROOT/'joint_extension25.json',{'target':str(TARGET),'cells':d['cells'],'uncovered':d['uncovered'],'records':[new[k] for k in sorted(keys-set(old))]})
    merged=merge_cells(cells);parts=[];names=[]
    for i in range(0,len(merged),40):
        name=f'extensionCells25Part{i//40}';names.append(name);body=',\n  '.join('('+', '.join(map(str,c))+')' for c in merged[i:i+40]);parts.append(f'def {name} : List (ℝ × ℝ × ℝ × ℝ) := [\n  {body}\n]')
    parts.append('def extensionCells25 : List (ℝ × ℝ × ℝ × ℝ) := '+' ++ '.join(names))
    (ROOT/'extension25_list.txt').write_text('\n\n'.join(parts)+'\n')
    print('new',len(new),'cells',len(cells),'remaining',len(pending),'required',len(keys-set(old)),'merged',len(merged),'coverage',float(1-area(pending)/Q(3,5)))
if __name__=='__main__':main()
