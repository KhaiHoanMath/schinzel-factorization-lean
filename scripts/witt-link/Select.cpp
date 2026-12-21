// Dependency selector for the exact pinned ABC solution export. Nothing is
// deserialised into a Lean environment here. Keep original lines byte for byte.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using id = uint32_t;
// Two edges suffice for applications and binders. The high bits identify a
// declaration edge or the extra pair of edges of a let expression. Expression
// zero is a sort. It is retained and also serves as the null edge.
constexpr id decl = 1u<<31, extra = 1u<<30;
struct Node { id line, a, b; };
struct Group { id line; vector<id> names, deps; };

static inline id parse(const char* p) {
    if (*p < '0' || *p > '9') throw runtime_error("bad field");
    id n = 0;
    do { n = n*10 + *p++ - '0'; } while (*p >= '0' && *p <= '9');
    return n;
}
static inline const char* findField(const char* p, const char* s) {
    auto q = strstr(p,s);
    if (!q) throw runtime_error(string("field not found: ")+s+" in "+p);
    return q+strlen(s);
}
static inline id field(const char* p, const char* s) {
    return parse(findField(p,s));
}
static void gather(const char *p, const char *s, vector<id>& out) {
    while ((p=strstr(p,s))) { p+=strlen(s); out.push_back(parse(p)); }
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string s;
    // The second pass copies only marked records, retaining their original
    // IDs. Unselected lines can leave gaps, which LeanExport.Parse accepts.
    if (argc==2 && string(argv[1])=="--extract") {
        ifstream keep("keep.bin",ios::binary);
        while (getline(cin,s)) {
            int yes = keep.get();
            if (yes<0) throw runtime_error("premature EOF of keep.bin");
            if (yes) cout << s << "\n";
        }
        if (keep.get()!=-1 || !cout) throw runtime_error("extraction failed");
        return 0;
    }
    if (argc!=2) throw runtime_error("expected filename of existing declarations");
    unordered_set<string> existing;
    ifstream in(argv[1]);
    while (getline(in,s)) existing.insert(s);
    if (existing.empty()) throw runtime_error("no existing declarations");
    unordered_set<string> roots = {
        "WittVanishing.Atlas.affineAbsLogHeight_lt",
        "WittVanishing.inVanishingRange_top",
        "WittVanishing.instHasSmallInterpolants"
    };
    // The first pass builds a compact graph. The input contains nearly
    // 70 million expression records. General JSON trees would be prohibitive.
    // Parse only fields of this hash-pinned export, whose key order is fixed.
    vector<id> todo;
    vector<string> names(1);
    vector<id> defs(1),nameLines(1),pres(1),nameRefs;
    vector<pair<id,id>> otherRefs;
    vector<Group> groups(1);
    vector<Node> exprs, extras;
    vector<char> keep;
    exprs.reserve(80000000);
    keep.reserve(85000000);
    names.reserve(1200000);
    groups.reserve(480000);
    while (getline(cin,s)) {
        id n=keep.size();
        keep.push_back(0);
        auto p=s.c_str();
        if (!n) { keep[n]=1;continue; }
        if (s.size() < 3) throw runtime_error("malformed export line");
        if (const char *q=strstr(p,"\"ie\":")) {
            id idx=parse(q+5);
            if (idx!=exprs.size()) throw runtime_error("expected dense expression IDs");
            id a=0,b=0;
            if (p[2]=='a') {
                a=field(p,"\"arg\":"); b=field(p,"\"fn\":");
            } else if (p[2]=='c') a=decl|field(p,"\"name\":");
            else if (p[2]=='l' || p[2]=='f' || strstr(p,"\"lam\":") || strstr(p,"\"letE\":")) {
                a=field(p,"\"body\":"); b=field(p,"\"type\":");
                if (strstr(p,"\"letE\":")) {
                    extras.push_back({n,b,field(p,"\"value\":")});
                    b=extra|(extras.size()-1);
                }
            } else if (strstr(p,"\"proj\":")) {
                a=field(p,"\"struct\":"); b=decl|field(p,"\"typeName\":");
            } else if (strstr(p,"\"mdata\":")) a=field(p,"\"expr\":");
            exprs.push_back({n,a,b});
            if (!idx) keep[n]=1;
            if (a&decl) otherRefs.emplace_back(n,a^decl);
            if (b&decl) otherRefs.emplace_back(n,b^decl);
            if (p[2]=='l' || p[2]=='f' || strstr(p,"\"lam\":") || strstr(p,"\"letE\":"))
                otherRefs.emplace_back(n,field(p,"\"name\":"));
        } else if (strstr(p,"\"in\":")) {
            id idx=field(p,"\"in\":");
            if (idx!=names.size()) throw runtime_error("expected dense name IDs");
            id pre=field(p,"\"pre\":");
            string part;
            if (strstr(p,"\"num\":")) part=to_string(field(p,"\"i\":"));
            else {
                auto a=findField(p,"\"str\":\"");
                auto end = strrchr(a,'"');
                if (!end) throw runtime_error("malformed name");
                part.assign(a,end-a);
            }
            names.push_back(pre ? names.at(pre)+"."+part : part);
            defs.push_back(0);
            nameLines.push_back(n);
            pres.push_back(pre);
        } else if (strstr(p,"\"il\":")) {
            keep[n]=1;
            gather(p,"\"param\":",nameRefs);
        }
        else {
            // An inductive family and all of its generated constructors
            // and recursors occur on one line and must be kept together.
            Group group{n,{},{}};
            gather(p,"\"name\":",group.names);
            gather(p,"\"type\":",group.deps);
            gather(p,"\"value\":",group.deps);
            gather(p,"\"rhs\":",group.deps);
            if (group.names.empty()) throw runtime_error("unrecognized line: "+s);
            for (id i:group.names) {
                if (defs.at(i)) throw runtime_error("declaration repeated: "+names.at(i));
                defs[i]=groups.size();
                if (roots.erase(names.at(i))) todo.push_back(decl|i);
            }
            for (auto key: {"\"ctor\":","\"induct\":"}){
                vector<id> r;
                gather(p,key,r);
                for (auto i:r) otherRefs.emplace_back(n,i);
            }
            for (auto key: {"\"levelParams\":[","\"all\":["}) {
                const char* r=p;
                while ((r=strstr(r,key))) {
                    r+=strlen(key);
                    while (*r!=']') {
                        otherRefs.emplace_back(n,parse(r));
                        while (*r>='0' && *r<='9') ++r;
                        if (*r==',') ++r;
                    }
                }
            }
            groups.push_back(std::move(group));
        }
    }
    if (!roots.empty()) throw runtime_error("missing target "+*roots.begin());
    cerr << names.size()<<" names, "<<groups.size()<<" groups, "<<exprs.size()<<" expressions\n";
    // Follow both types and proof terms, stopping at existing constants.
    // A name match is merely a proposed stopping point. The kernel checks
    // every application against the actual local types and definitions.
    size_t ng=0,ne=0;
    while (!todo.empty()) {
        auto i=todo.back(); todo.pop_back();
        if (i&decl) {
            auto j=i^decl;
            if (existing.count(names.at(j))) continue;
            if (!defs.at(j)) throw runtime_error("declaration missing: "+names.at(j));
            const auto& group=groups.at(defs[j]);
            if (keep[group.line]) continue;
            keep[group.line]=1;
            ++ng;
            for (auto k:group.names) nameRefs.push_back(k);
            for (auto k:group.names) cout << names.at(k) << "\n";
            for (auto d:group.deps) todo.push_back(d);
        } else {
            auto node=exprs.at(i);
            if (keep[node.line]) continue;
            keep[node.line]=1; ++ne;
            todo.push_back(node.a);
            if (node.b&extra) {
                auto x=extras.at(node.b^extra);
                todo.push_back(x.a);
                todo.push_back(x.b);
            } else todo.push_back(node.b);
        }
    }
    // Names also occur in universe parameters and binders. Keep these
    // and all their hierarchical prefixes in addition to declaration names.
    for (auto item:otherRefs) if (keep.at(item.first)) nameRefs.push_back(item.second);
    for (auto i:nameRefs) {
        while (i && !keep.at(nameLines.at(i))) {
            keep[nameLines[i]]=1;
            i=pres[i];
        }
    }
    cerr << ng << " new declaration groups, " << ne << " expressions, "
         << count(keep.begin(),keep.end(),1) << " lines to replay\n";
    ofstream out("keep.bin",ios::binary);
    out.write(keep.data(),keep.size());
    if (!out) throw runtime_error("writing keep.bin failed");
}
